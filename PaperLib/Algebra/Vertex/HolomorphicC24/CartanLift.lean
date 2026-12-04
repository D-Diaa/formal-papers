/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Vertex.HolomorphicC24.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lattice-VOA Cartan Embeddings, Isometry Lifts, and Cyclic Orbifold Specifications

Foundational structural theory (proved entirely under standard Lean axioms) for lattice-VOA Cartan
embeddings, lifted lattice isometries, automorphism eigenspace vertex modules, and the canonical
cyclic-orbifold specification `IsLatticeCyclicOrbifold` for strongly regular holomorphic $c = 24$
vertex operator algebras (Borcherds 1986; Frenkel--Lepowsky--Meurman 1988; Dong--Lepowsky 1993;
Dong--Mason 1997; van Ekeren--Möller--Scheithauer 2020; Chigira--Lam--Miyamoto 2022).

## Main definitions

* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.latticeWeightSpace`:
  the simultaneous Heisenberg zero-mode weight space $V^\iota(\alpha)$ of a lattice vector $\alpha$.
* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.LatticeCartanEmbedding`:
  a lattice-VOA Cartan embedding $\iota : W \hookrightarrow V_{(1)}$ with maximal abelian image,
  bilinear form pairing via $1$-modes, and exact integral-lattice $0$-mode spectrum.
* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.LatticeIsometryLift`:
  witness that a VOA automorphism $\varphi$ lifts a lattice isometry $\tau \in \mathrm{O}(L)$ along
  a Cartan embedding $\iota$ via $\varphi(\iota(u)) = \iota(\tau(u))$.
* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.autEigenspace`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.autEigenspaceModule`:
  the $\mu$-eigenspace of a formal vertex algebra automorphism $g$ equipped with its canonical
  `FormalVertexModule` structure over the fixed-point subalgebra `fixedVOA A g`.
* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.IsLatticeCyclicOrbifold`:
  structural specification characterizing the cyclic orbifold $V_0^{[\tilde{g}]}$ of a lattice
  VOA $V_0$ by a lifted automorphism $\tilde{g} = \hat{\tau}\exp(2\pi i \beta(0))$ of order `ord`
  via the conformal fixed-point equivalence $W^\zeta \simeq V_0^{\tilde{g}}$ and Lagrangian
  transversality of $\zeta$- and $\tilde{g}$-eigenspaces in $\mathrm{Rep}(V_0^{\tilde{g}})$.

## Main results

All theorems in this module are proved under standard Lean axioms in
`PaperLib.VertexOperatorAlgebra.HolomorphicC24`:

* `fixedVOAEquiv_of_iso`, `LatticeCartanEmbedding.injective`,
  `LatticeCartanEmbedding.finrank_wt_one_eq_of_not_hasNonAbelianWeightOne`,
  `LatticeIsometryLift.isometry_unique`, `LatticeIsometryLift.map_mem_latticeWeightSpace`,
  `LatticeIsometryLift.orderOf_dvd`, `LatticeIsometryLift.mapIso`,
  `LatticeIsometryLift.mapIso_apply`, `LatticeIsometryLift.exists_conj_of_finrank_wt_one`,
  `isSubmodule_autEigenspace`, `autEigenspaceModule_coe_ncoeff_apply`,
  `isLatticeCyclicOrbifold_iff`, `IsLatticeCyclicOrbifold.isIso_of_order_one`,
  `IsLatticeCyclicOrbifold.of_isIso`, `IsLatticeCyclicOrbifold.of_base_isIso`,
  `IsLatticeCyclicOrbifold.orderOf_dvd`, `IsLatticeCyclicOrbifold.conj`,
  `IsLatticeCyclicOrbifold.not_refl_transversal`, `exists_int_form_sub_of_exp_smul_eq`.

## References

* R. E. Borcherds, *Vertex algebras, Kac-Moody algebras, and the Monster*,
  Proc. Natl. Acad. Sci. USA 83 (1986), 3068–3071, doi:10.1073/pnas.83.10.3068.
* I. B. Frenkel, J. Lepowsky, and A. Meurman, *Vertex Operator Algebras and the Monster*,
  Pure Appl. Math., vol. 134, Academic Press, Boston, 1988.
* C. Dong and J. Lepowsky, *Generalized Vertex Algebras and Relative Vertex Operators*,
  Progr. Math., vol. 112, Birkhäuser, Boston, 1993.
* C. Dong and G. Mason, *On quantum Galois theory*,
  Duke Math. J. 86 (1997), 305–321, doi:10.1215/S0012-7094-97-08609-9.
* J. van Ekeren, S. Möller, and N. R. Scheithauer, *Construction and classification of
  holomorphic vertex operator algebras*, J. Reine Angew. Math. 759 (2020), 61–99,
  doi:10.1515/crelle-2017-0046.
* N. Chigira, C. H. Lam, and M. Miyamoto, *Orbifold construction and Lorentzian construction of
  Leech lattice vertex operator algebra*, J. Algebra 593 (2022), 26–71,
  doi:10.1016/j.jalgebra.2021.11.006.
-/

public section

noncomputable section

namespace PaperLib.VertexOperatorAlgebra.HolomorphicC24

open TauCeti TauCeti.FormalVertexAxioms TauCeti.IntegralLattice PaperLib.Algebra.Vertex
open scoped VertexOperator

/-! ### 1. Fixed-point transport and automorphism eigenspace vertex modules -/

/-- Under standard Lean axioms, transporting an automorphism `τ₁ : Iso V₁ V₁` along an
isomorphism `e : Iso V₁ V₂` via `τ₂ = (e.symm.trans τ₁).trans e` preserves `orderOf` and induces
a conformal equivalence of fixed-point subalgebras. -/
theorem fixedVOAEquiv_of_iso {V₁ V₂ : HolomorphicC24VOA} (e : HolomorphicC24VOA.Iso V₁ V₂)
    (τ₁ : HolomorphicC24VOA.Iso V₁ V₁) :
    let τ₂ : HolomorphicC24VOA.Iso V₂ V₂ := (e.symm.trans τ₁).trans e
    orderOf τ₂ = orderOf τ₁ ∧
      ∃ eqv : FormalVertexEquiv (fixedVOA V₁.va τ₁.toEquiv) (fixedVOA V₂.va τ₂.toEquiv),
        eqv (fixedOmega V₁ τ₁) = fixedOmega V₂ τ₂ := by
  intro τ₂
  have hτ₂_apply : ∀ y : V₂, τ₂.toEquiv y = e.toEquiv (τ₁.toEquiv (e.symm.toEquiv y)) := fun y ↦ by
    simp only [τ₂, HolomorphicC24VOA.Iso.trans_apply]
  have hpow : ∀ k : ℕ, τ₂ ^ k = (e.symm.trans (τ₁ ^ k)).trans e := by
    intro k
    induction k with
    | zero =>
      ext x
      simp only [pow_zero, HolomorphicC24VOA.Iso.one_apply, HolomorphicC24VOA.Iso.trans_apply,
        HolomorphicC24VOA.Iso.symm_apply, e.toEquiv.apply_symm_apply]
    | succ k ih =>
      ext x
      rw [pow_succ', HolomorphicC24VOA.Iso.mul_apply, ih, hτ₂_apply, pow_succ']
      simp only [HolomorphicC24VOA.Iso.trans_apply, HolomorphicC24VOA.Iso.symm_apply,
        HolomorphicC24VOA.Iso.mul_apply, e.toEquiv.symm_apply_apply]
  have hdvd1 : orderOf τ₁ ∣ orderOf τ₂ := by
    refine orderOf_dvd_iff_pow_eq_one.mpr ?_
    have h1 := pow_orderOf_eq_one τ₂
    rw [hpow (orderOf τ₂)] at h1
    ext x
    have hx := congrArg
      (fun (f : HolomorphicC24VOA.Iso V₂ V₂) ↦ e.symm.toEquiv (f.toEquiv (e.toEquiv x))) h1
    simp only [HolomorphicC24VOA.Iso.trans_apply, HolomorphicC24VOA.Iso.symm_apply,
      HolomorphicC24VOA.Iso.one_apply, e.toEquiv.symm_apply_apply] at hx
    rw [HolomorphicC24VOA.Iso.one_apply]
    exact hx
  have hdvd2 : orderOf τ₂ ∣ orderOf τ₁ := by
    refine orderOf_dvd_iff_pow_eq_one.mpr ?_
    rw [hpow (orderOf τ₁), pow_orderOf_eq_one]
    ext x
    simp only [HolomorphicC24VOA.Iso.trans_apply, HolomorphicC24VOA.Iso.symm_apply,
      HolomorphicC24VOA.Iso.one_apply, e.toEquiv.apply_symm_apply]
  refine ⟨Nat.dvd_antisymm hdvd2 hdvd1, ?_⟩
  have hmem_fwd : ∀ x : V₁, x ∈ fixedSubmodule V₁.va τ₁.toEquiv →
      e.toEquiv x ∈ fixedSubmodule V₂.va τ₂.toEquiv := by
    intro x hx
    rw [mem_fixedSubmodule_iff] at hx ⊢
    rw [hτ₂_apply]
    simp only [HolomorphicC24VOA.Iso.symm_apply, e.toEquiv.symm_apply_apply, hx]
  have hmem_bwd : ∀ y : V₂, y ∈ fixedSubmodule V₂.va τ₂.toEquiv →
      e.symm.toEquiv y ∈ fixedSubmodule V₁.va τ₁.toEquiv := by
    intro y hy
    rw [mem_fixedSubmodule_iff] at hy ⊢
    rw [hτ₂_apply] at hy
    have h2 := congrArg e.symm.toEquiv hy
    simpa only [HolomorphicC24VOA.Iso.symm_apply, e.toEquiv.symm_apply_apply] using h2
  let eLin : fixedSubmodule V₁.va τ₁.toEquiv ≃ₗ[ℂ] fixedSubmodule V₂.va τ₂.toEquiv :=
    { toFun := fun x ↦ ⟨e.toEquiv x.1, hmem_fwd x.1 x.2⟩
      invFun := fun y ↦ ⟨e.symm.toEquiv y.1, hmem_bwd y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.toEquiv.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.toEquiv.apply_symm_apply y.1)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add e.toEquiv x₁.1 x₂.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e.toEquiv c x.1) }
  let hsub₁ := isVertexSubalgebra_fixedSubmodule V₁.va τ₁.toEquiv
  let hsub₂ := isVertexSubalgebra_fixedSubmodule V₂.va τ₂.toEquiv
  refine ⟨{
    toLinearEquiv := eLin
    map_vacuum' := Subtype.ext <| by
      change e.toEquiv (hsub₁.formalVertexAxioms.vacuum : V₁) =
        (hsub₂.formalVertexAxioms.vacuum : V₂)
      rw [hsub₁.formalVertexAxioms_vacuum, hsub₂.formalVertexAxioms_vacuum]
      exact e.toEquiv.map_vacuum
    map_ncoeff' := fun a b n ↦ Subtype.ext <| by
      change e.toEquiv ((VertexOperator.ncoeff (hsub₁.formalVertexAxioms.field a) n b : V₁)) =
        ((VertexOperator.ncoeff (hsub₂.formalVertexAxioms.field ⟨e.toEquiv a.1, hmem_fwd a.1 a.2⟩) n
          ⟨e.toEquiv b.1, hmem_fwd b.1 b.2⟩ : V₂))
      rw [hsub₁.coe_ncoeff_formalVertexAxioms_field_apply,
        hsub₂.coe_ncoeff_formalVertexAxioms_field_apply]
      exact e.toEquiv.map_ncoeff a.1 b.1 n }, Subtype.ext e.map_omega⟩

/-- For a complex formal vertex algebra `A`, an automorphism `g : FormalVertexEquiv A A`, and a
complex scalar `μ`, the **`μ`-eigenspace** $\{ x \in U \mid g(x) = \mu x \}$. -/
@[expose] def autEigenspace {U : Type*} [AddCommGroup U] [Module ℂ U]
    (A : FormalVertexAxioms ℂ U) (g : FormalVertexEquiv A A) (μ : ℂ) : Submodule ℂ U where
  carrier := { x : U | g x = μ • x }
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change g (x + y) = μ • (x + y)
    rw [map_add, hx, hy, smul_add]
  smul_mem' c {x} hx := by
    change g (c • x) = μ • (c • x)
    rw [map_smul, hx, smul_comm]

/-- Membership characterization of `autEigenspace`. -/
theorem mem_autEigenspace_iff {U : Type*} [AddCommGroup U] [Module ℂ U]
    (A : FormalVertexAxioms ℂ U) (g : FormalVertexEquiv A A) (μ : ℂ) (x : U) :
    x ∈ autEigenspace A g μ ↔ g x = μ • x :=
  Iff.rfl

/-- Every eigenspace `autEigenspace A g μ` is a vertex submodule of `A` viewed as a module over the
fixed-point vertex subalgebra `fixedVOA A g`. -/
theorem isSubmodule_autEigenspace {U : Type*} [AddCommGroup U] [Module ℂ U]
    (A : FormalVertexAxioms ℂ U) (g : FormalVertexEquiv A A) (μ : ℂ) :
    ((PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A).comap
        (isVertexSubalgebra_fixedSubmodule A g).subtypeHom).IsSubmodule
      (autEigenspace A g μ) := by
  rw [FormalVertexModule.isSubmodule_iff]
  intro a u hu n
  rw [mem_autEigenspace_iff] at hu ⊢
  have ha : g a.1 = a.1 := (mem_fixedSubmodule_iff A g a.1).mp a.2
  rw [FormalVertexModule.comap_field_apply,
    PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.subtypeHom_apply,
    PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field]
  rw [g.map_ncoeff, ha, hu, map_smul]

/-- The `μ`-eigenspace `autEigenspace A g μ` equipped with its canonical `FormalVertexModule`
structure over the fixed-point vertex subalgebra `fixedVOA A g`. -/
def autEigenspaceModule {U : Type*} [AddCommGroup U] [Module ℂ U]
    (A : FormalVertexAxioms ℂ U) (g : FormalVertexEquiv A A) (μ : ℂ) :
    FormalVertexModule (fixedVOA A g) (autEigenspace A g μ) :=
  (isSubmodule_autEigenspace A g μ).submodule

/-- Evaluation formula for modes of `autEigenspaceModule`: modes agree with the ambient vertex
algebra `A`. -/
theorem autEigenspaceModule_coe_ncoeff_apply {U : Type*} [AddCommGroup U] [Module ℂ U]
    (A : FormalVertexAxioms ℂ U) (g : FormalVertexEquiv A A) (μ : ℂ)
    (a : fixedSubmodule A g) (n : ℤ) (u : autEigenspace A g μ) :
    ((((autEigenspaceModule A g μ).field a)[[n]]) u : U) = ((A.field a.1)[[n]]) u.1 := by
  rw [autEigenspaceModule, FormalVertexModule.IsSubmodule.coe_ncoeff_submodule_field_apply,
    FormalVertexModule.comap_field_apply,
    PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.subtypeHom_apply,
    PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field]

private def fixedVOAEquivOfIso {V₁ V₂ : HolomorphicC24VOA} (e : HolomorphicC24VOA.Iso V₁ V₂)
    (τ₁ : HolomorphicC24VOA.Iso V₁ V₁) :
    FormalVertexEquiv (fixedVOA V₁.va τ₁.toEquiv)
      (fixedVOA V₂.va ((e.symm.trans τ₁).trans e).toEquiv) := by
  let τ₂ := (e.symm.trans τ₁).trans e
  have hmem_fwd : ∀ x : V₁, x ∈ fixedSubmodule V₁.va τ₁.toEquiv →
      e.toEquiv x ∈ fixedSubmodule V₂.va τ₂.toEquiv := by
    intro x hx
    rw [mem_fixedSubmodule_iff] at hx ⊢
    simp only [τ₂, HolomorphicC24VOA.Iso.trans_apply, HolomorphicC24VOA.Iso.symm_apply,
      e.toEquiv.symm_apply_apply, hx]
  have hmem_bwd : ∀ y : V₂, y ∈ fixedSubmodule V₂.va τ₂.toEquiv →
      e.symm.toEquiv y ∈ fixedSubmodule V₁.va τ₁.toEquiv := by
    intro y hy
    rw [mem_fixedSubmodule_iff] at hy ⊢
    simp only [τ₂, HolomorphicC24VOA.Iso.trans_apply, HolomorphicC24VOA.Iso.symm_apply] at hy
    have h2 := congrArg e.symm.toEquiv hy
    simpa only [HolomorphicC24VOA.Iso.symm_apply, e.toEquiv.symm_apply_apply] using h2
  let eLin : fixedSubmodule V₁.va τ₁.toEquiv ≃ₗ[ℂ] fixedSubmodule V₂.va τ₂.toEquiv :=
    { toFun := fun x ↦ ⟨e.toEquiv x.1, hmem_fwd x.1 x.2⟩
      invFun := fun y ↦ ⟨e.symm.toEquiv y.1, hmem_bwd y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.toEquiv.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.toEquiv.apply_symm_apply y.1)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add e.toEquiv x₁.1 x₂.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e.toEquiv c x.1) }
  let hsub₁ := isVertexSubalgebra_fixedSubmodule V₁.va τ₁.toEquiv
  let hsub₂ := isVertexSubalgebra_fixedSubmodule V₂.va τ₂.toEquiv
  exact
    { toLinearEquiv := eLin
      map_vacuum' := Subtype.ext <| by
        change e.toEquiv (hsub₁.formalVertexAxioms.vacuum : V₁) =
          (hsub₂.formalVertexAxioms.vacuum : V₂)
        rw [hsub₁.formalVertexAxioms_vacuum, hsub₂.formalVertexAxioms_vacuum]
        exact e.toEquiv.map_vacuum
      map_ncoeff' := fun a b n ↦ Subtype.ext <| by
        change e.toEquiv ((VertexOperator.ncoeff (hsub₁.formalVertexAxioms.field a) n b : V₁)) =
          ((VertexOperator.ncoeff (hsub₂.formalVertexAxioms.field ⟨e.toEquiv a.1, hmem_fwd a.1 a.2⟩)
            n ⟨e.toEquiv b.1, hmem_fwd b.1 b.2⟩ : V₂))
        rw [hsub₁.coe_ncoeff_formalVertexAxioms_field_apply,
          hsub₂.coe_ncoeff_formalVertexAxioms_field_apply]
        exact e.toEquiv.map_ncoeff a.1 b.1 n }

private lemma fixedVOAEquivOfIso_apply {V₁ V₂ : HolomorphicC24VOA} (e : HolomorphicC24VOA.Iso V₁ V₂)
    (τ₁ : HolomorphicC24VOA.Iso V₁ V₁) (a : fixedSubmodule V₁.va τ₁.toEquiv) :
    (fixedVOAEquivOfIso e τ₁ a : V₂) = e.toEquiv a.1 :=
  rfl

private def autEigenspaceModuleEquivOfIso {V₁ V₂ : HolomorphicC24VOA}
    (e : HolomorphicC24VOA.Iso V₁ V₂) (τ₁ : HolomorphicC24VOA.Iso V₁ V₁) (μ : ℂ) :
    FormalVertexModuleEquiv
      (autEigenspaceModule V₁.va τ₁.toEquiv μ)
      ((autEigenspaceModule V₂.va ((e.symm.trans τ₁).trans e).toEquiv μ).comap
        (fixedVOAEquivOfIso e τ₁).toFormalVertexHom) := by
  let τ₂ := (e.symm.trans τ₁).trans e
  have hfwd : ∀ x : V₁, x ∈ autEigenspace V₁.va τ₁.toEquiv μ →
      e.toEquiv x ∈ autEigenspace V₂.va τ₂.toEquiv μ := by
    intro x hx
    rw [mem_autEigenspace_iff] at hx ⊢
    simp only [τ₂, HolomorphicC24VOA.Iso.trans_apply, HolomorphicC24VOA.Iso.symm_apply,
      e.toEquiv.symm_apply_apply, hx, map_smul]
  have hbwd : ∀ y : V₂, y ∈ autEigenspace V₂.va τ₂.toEquiv μ →
      e.symm.toEquiv y ∈ autEigenspace V₁.va τ₁.toEquiv μ := by
    intro y hy
    rw [mem_autEigenspace_iff] at hy ⊢
    simp only [τ₂, HolomorphicC24VOA.Iso.trans_apply, HolomorphicC24VOA.Iso.symm_apply] at hy
    have h2 := congrArg e.symm.toEquiv hy
    simpa only [HolomorphicC24VOA.Iso.symm_apply, e.toEquiv.symm_apply_apply, map_smul] using h2
  let eLin : autEigenspace V₁.va τ₁.toEquiv μ ≃ₗ[ℂ] autEigenspace V₂.va τ₂.toEquiv μ :=
    { toFun := fun x ↦ ⟨e.toEquiv x.1, hfwd x.1 x.2⟩
      invFun := fun y ↦ ⟨e.symm.toEquiv y.1, hbwd y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.toEquiv.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.toEquiv.apply_symm_apply y.1)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add e.toEquiv x₁.1 x₂.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e.toEquiv c x.1) }
  refine ⟨eLin, fun a n u ↦ Subtype.ext ?_⟩
  change e.toEquiv ((((autEigenspaceModule V₁.va τ₁.toEquiv μ).field a)[[n]]) u : V₁) =
    (((((autEigenspaceModule V₂.va τ₂.toEquiv μ).comap
      (fixedVOAEquivOfIso e τ₁).toFormalVertexHom).field a)[[n]]) ⟨e.toEquiv u.1, hfwd u.1 u.2⟩ :
      V₂)
  rw [FormalVertexModule.comap_field_apply, autEigenspaceModule, autEigenspaceModule,
    FormalVertexModule.IsSubmodule.coe_ncoeff_submodule_field_apply,
    FormalVertexModule.IsSubmodule.coe_ncoeff_submodule_field_apply,
    FormalVertexModule.comap_field_apply, FormalVertexModule.comap_field_apply,
    PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.subtypeHom_apply,
    PaperLib.Algebra.Vertex.FormalVertexAxioms.IsVertexSubalgebra.subtypeHom_apply,
    PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field,
    PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field]
  have ha : (((fixedVOAEquivOfIso e τ₁).toFormalVertexHom a : fixedSubmodule V₂.va τ₂.toEquiv) :
      V₂) = e.toEquiv a.1 := by
    rw [FormalVertexEquiv.coe_toFormalVertexHom]
    exact fixedVOAEquivOfIso_apply e τ₁ a
  rw [ha, e.toEquiv.map_ncoeff]

/-! ### 2. Lattice-VOA Cartan embeddings and isometry lifts -/

/-- For a $\mathbb{Q}$-semilinear map `ι : W →ₛₗ[Rat.castHom ℂ] V` into a complex formal vertex
algebra `va` equipped with an integral lattice `L : IntegralLattice W`, the **`α`-weight space**
$V^\iota(\alpha) = \{ x \in V \mid \forall u \in W,\ \iota(u)_{(0)} x =
\langle u, \alpha \rangle_L x \}$ for the Heisenberg zero-mode action. -/
@[expose] def latticeWeightSpace {W V : Type*} [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℂ V] (va : FormalVertexAxioms ℂ V) (L : IntegralLattice W)
    (ι : W →ₛₗ[Rat.castHom ℂ] V) (α : W) : Submodule ℂ V where
  carrier := { x : V | ∀ u : W, ((va.field (ι u))[[0]]) x = (L.form u α : ℂ) • x }
  zero_mem' := fun u ↦ by simp
  add_mem' {x y} hx hy u := by rw [map_add, hx u, hy u, smul_add]
  smul_mem' c {x} hx u := by rw [map_smul, hx u, smul_comm]

/-- Membership characterization of `latticeWeightSpace`. -/
theorem mem_latticeWeightSpace_iff {W V : Type*} [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℂ V] (va : FormalVertexAxioms ℂ V) (L : IntegralLattice W)
    (ι : W →ₛₗ[Rat.castHom ℂ] V) (α : W) (x : V) :
    x ∈ latticeWeightSpace va L ι α ↔
      ∀ u : W, ((va.field (ι u))[[0]]) x = (L.form u α : ℂ) • x :=
  Iff.rfl

/-- A **lattice-VOA Cartan embedding** $\iota : W \hookrightarrow V_{(1)}$ of an integral lattice
`L : IntegralLattice W` into a graded complex formal vertex algebra `(va, wt)`: a
$\mathbb{Q}$-semilinear map into the weight-one space whose image is a maximal abelian subalgebra
of `wt 1`, whose $1$-mode pairing reproduces `L.form`, and whose simultaneous $0$-mode spectrum on
`V` is precisely the integral lattice `L.carrier`. -/
@[ext]
structure LatticeCartanEmbedding {W V : Type*} [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℂ V] (L : IntegralLattice W)
    (va : FormalVertexAxioms ℂ V) (wt : ℤ → Submodule ℂ V) where
  /-- Underlying $\mathbb{Q}$-semilinear map into the vertex algebra state space. -/
  toLinearMap : W →ₛₗ[Rat.castHom ℂ] V
  /-- The image lies in the conformal weight-one subspace `wt 1`. -/
  map_mem_wt_one : ∀ u : W, toLinearMap u ∈ wt 1
  /-- The Cartan subalgebra is abelian under $0$-modes. -/
  ncoeff_zero_eq_zero : ∀ u v : W,
    ((va.field (toLinearMap u))[[0]]) (toLinearMap v) = 0
  /-- The $1$-mode pairing reproduces the lattice bilinear form `L.form`. -/
  ncoeff_one_eq_form : ∀ u v : W,
    ((va.field (toLinearMap u))[[1]]) (toLinearMap v) = (L.form u v : ℂ) • va.vacuum
  /-- The Cartan subalgebra is maximal abelian in `wt 1`. -/
  mem_span_of_comm : ∀ x ∈ wt 1,
    (∀ u : W, ((va.field (toLinearMap u))[[0]]) x = 0) →
      x ∈ Submodule.span ℂ (Set.range toLinearMap)
  /-- Every integral lattice vector $\alpha \in L$ occurs as a simultaneous $0$-mode weight on
  `V`. -/
  weightSpace_ne_bot_of_mem : ∀ α ∈ L.carrier,
    ∃ x : V, x ≠ 0 ∧ ∀ u : W,
      ((va.field (toLinearMap u))[[0]]) x = (L.form u α : ℂ) • x
  /-- Every simultaneous $0$-mode weight functional on `V` is represented by an integral lattice
  vector $\alpha \in L$. -/
  exists_mem_of_weightVector : ∀ μ : W →ₛₗ[Rat.castHom ℂ] ℂ,
    (∃ x : V, x ≠ 0 ∧ ∀ u : W, ((va.field (toLinearMap u))[[0]]) x = μ u • x) →
    ∃ α ∈ L.carrier, ∀ u : W, μ u = (L.form u α : ℂ)

/-- A **lattice-VOA isometry lift** witnessing that a formal vertex algebra automorphism
`φ : FormalVertexEquiv va va` lifts a lattice isometry `τ : Isometry L L` along a Cartan
embedding `toLatticeCartanEmbedding : LatticeCartanEmbedding L va wt` via the equivariance law
$\varphi(\iota(u)) = \iota(\tau(u))$ for all $u \in W$. -/
@[ext]
structure LatticeIsometryLift {W V : Type*} [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℂ V] (L : IntegralLattice W)
    (va : FormalVertexAxioms ℂ V) (wt : ℤ → Submodule ℂ V)
    (τ : Isometry L L) (φ : FormalVertexEquiv va va)
    extends LatticeCartanEmbedding L va wt where
  /-- Action compatibility on the Cartan subalgebra: $\varphi(\iota(u)) = \iota(\tau(u))$. -/
  map_apply : ∀ u : W, φ (toLinearMap u) = toLinearMap (τ u)

private lemma vacuum_ne_zero_of_holomorphicC24 (V : HolomorphicC24VOA) :
    V.va.vacuum ≠ 0 := by
  intro h0
  obtain ⟨x, y, hxy⟩ := V.isHolomorphic.isCFTTypeVOA.nontrivial.exists_pair_ne
  have hzero : ∀ z : V, z = 0 := fun z ↦ by
    have hz := V.va.ncoeff_neg_one_field_apply_vacuum z
    rw [h0, map_zero] at hz
    exact hz.symm
  exact hxy ((hzero x).trans (hzero y).symm)

/-- Under standard Lean axioms, every lattice-VOA Cartan embedding of a positive-definite integral
lattice into a vertex algebra with nonzero vacuum is injective. -/
theorem LatticeCartanEmbedding.injective {W V : Type*} [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℂ V] {L : IntegralLattice W} {va : FormalVertexAxioms ℂ V}
    {wt : ℤ → Submodule ℂ V} (ι : LatticeCartanEmbedding L va wt)
    (hpos : L.IsPosDef) (hvac : va.vacuum ≠ 0) :
    Function.Injective ι.toLinearMap := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  by_contra hu0
  have h1 := ι.ncoeff_one_eq_form u u
  rw [hu, map_zero] at h1
  change (0 : V) = (L.form u u : ℂ) • va.vacuum at h1
  have hq : (L.form u u : ℂ) = 0 := (smul_eq_zero.mp h1.symm).resolve_right hvac
  exact (ne_of_gt (hpos u hu0)) (Rat.cast_eq_zero.mp hq)

/-- Under standard Lean axioms, a formal vertex automorphism `φ` lifts at most one lattice
isometry `τ` along a fixed Cartan embedding `ι` of a positive-definite lattice (whenever
`va.vacuum ≠ 0`). -/
theorem LatticeIsometryLift.isometry_unique {W V : Type*} [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℂ V] {L : IntegralLattice W} {va : FormalVertexAxioms ℂ V}
    {wt : ℤ → Submodule ℂ V} {τ₁ τ₂ : Isometry L L} {φ : FormalVertexEquiv va va}
    (l₁ : LatticeIsometryLift L va wt τ₁ φ) (l₂ : LatticeIsometryLift L va wt τ₂ φ)
    (hemb : l₁.toLatticeCartanEmbedding = l₂.toLatticeCartanEmbedding)
    (hpos : L.IsPosDef) (hvac : va.vacuum ≠ 0) :
    τ₁ = τ₂ := by
  have hinj := l₁.toLatticeCartanEmbedding.injective hpos hvac
  ext u
  apply hinj
  have h2 := l₂.map_apply u
  rw [← hemb] at h2
  exact (l₁.map_apply u).symm.trans h2

/-- Under standard Lean axioms, a lifted lattice isometry maps the `α`-weight space into the
`τ α`-weight space. -/
theorem LatticeIsometryLift.map_mem_latticeWeightSpace {W V : Type*} [AddCommGroup W]
    [Module ℚ W] [AddCommGroup V] [Module ℂ V] {L : IntegralLattice W}
    {va : FormalVertexAxioms ℂ V} {wt : ℤ → Submodule ℂ V}
    {τ : Isometry L L} {φ : FormalVertexEquiv va va}
    (l : LatticeIsometryLift L va wt τ φ) {α : W} {x : V}
    (hx : x ∈ latticeWeightSpace va L l.toLinearMap α) :
    φ x ∈ latticeWeightSpace va L l.toLinearMap (τ α) := by
  rw [mem_latticeWeightSpace_iff] at hx ⊢
  intro u
  have hpre : φ (l.toLinearMap (τ.symm u)) = l.toLinearMap u := by
    rw [l.map_apply, τ.apply_symm_apply]
  rw [← hpre, ← φ.map_ncoeff, hx (τ.symm u), map_smul]
  have hform : L.form (τ.symm u) α = L.form u (τ α) := by
    have h := τ.map_app (τ.symm u) α
    rw [τ.apply_symm_apply] at h
    exact h.symm
  rw [hform]

/-- Under standard Lean axioms, for a positive-definite lattice `L`, the order of `τ` divides the
order of any VOA automorphism `φ : HolomorphicC24VOA.Iso V V` lifting `τ`. -/
theorem LatticeIsometryLift.orderOf_dvd {W : Type*} [AddCommGroup W] [Module ℚ W]
    {L : IntegralLattice W} {V : HolomorphicC24VOA}
    {τ : Isometry L L} {φ : HolomorphicC24VOA.Iso V V}
    (l : LatticeIsometryLift L V.va V.wt τ φ.toEquiv) (hpos : L.IsPosDef) :
    orderOf τ ∣ orderOf φ := by
  have hpow : ∀ k : ℕ, ∀ u : W, (φ ^ k).toEquiv (l.toLinearMap u) = l.toLinearMap ((τ ^ k) u) := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ', HolomorphicC24VOA.Iso.mul_apply, ih, l.map_apply, pow_succ',
        Isometry.mul_apply]
  refine orderOf_dvd_iff_pow_eq_one.mpr ?_
  have hinj := l.toLatticeCartanEmbedding.injective hpos (vacuum_ne_zero_of_holomorphicC24 V)
  ext u
  apply hinj
  have h1 := hpow (orderOf φ) u
  rw [pow_orderOf_eq_one, HolomorphicC24VOA.Iso.one_apply] at h1
  rw [Isometry.one_apply]
  exact h1.symm

/-- Under standard Lean axioms, transporting a `LatticeIsometryLift` along a VOA isomorphism
`e : HolomorphicC24VOA.Iso V₁ V₂` yields a `LatticeIsometryLift` for the conjugated automorphism
`(e.symm.trans φ).trans e`. -/
def LatticeIsometryLift.mapIso {W : Type*} [AddCommGroup W] [Module ℚ W]
    {L : IntegralLattice W} {V₁ V₂ : HolomorphicC24VOA}
    {τ : Isometry L L} {φ : HolomorphicC24VOA.Iso V₁ V₁}
    (l : LatticeIsometryLift L V₁.va V₁.wt τ φ.toEquiv) (e : HolomorphicC24VOA.Iso V₁ V₂) :
    LatticeIsometryLift L V₂.va V₂.wt τ ((e.symm.trans φ).trans e).toEquiv where
  toLinearMap := e.toEquiv.toLinearEquiv.toLinearMap.comp l.toLinearMap
  map_mem_wt_one u := e.map_wt_mem (l.map_mem_wt_one u)
  ncoeff_zero_eq_zero u v := by
    change ((V₂.va.field (e.toEquiv (l.toLinearMap u)))[[0]]) (e.toEquiv (l.toLinearMap v)) = 0
    rw [← e.toEquiv.map_ncoeff, l.ncoeff_zero_eq_zero, map_zero]
  ncoeff_one_eq_form u v := by
    change ((V₂.va.field (e.toEquiv (l.toLinearMap u)))[[1]]) (e.toEquiv (l.toLinearMap v)) =
      (L.form u v : ℂ) • V₂.va.vacuum
    rw [← e.toEquiv.map_ncoeff, l.ncoeff_one_eq_form, map_smul, e.toEquiv.map_vacuum]
  mem_span_of_comm y hy hcomm := by
    have hx_wt : e.symm.toEquiv y ∈ V₁.wt 1 := e.symm.map_wt_mem hy
    have hx_comm : ∀ u : W, ((V₁.va.field (l.toLinearMap u))[[0]]) (e.symm.toEquiv y) = 0 := by
      intro u
      apply e.toEquiv.injective
      change e.toEquiv (((V₁.va.field (l.toLinearMap u))[[0]]) (e.symm.toEquiv y)) = e.toEquiv 0
      rw [e.toEquiv.map_ncoeff, HolomorphicC24VOA.Iso.symm_apply, e.toEquiv.apply_symm_apply,
        map_zero]
      exact hcomm u
    have hx_mem := l.mem_span_of_comm (e.symm.toEquiv y) hx_wt hx_comm
    have hmap :
        Submodule.map e.toEquiv.toLinearEquiv.toLinearMap
          (Submodule.span ℂ (Set.range l.toLinearMap)) =
          Submodule.span ℂ
            (Set.range (e.toEquiv.toLinearEquiv.toLinearMap.comp l.toLinearMap)) := by
      rw [Submodule.map_span]
      congr 1; ext z; simp [Set.mem_image, Set.mem_range]
    have hy_mem : y ∈ Submodule.map e.toEquiv.toLinearEquiv.toLinearMap
        (Submodule.span ℂ (Set.range l.toLinearMap)) :=
      ⟨e.symm.toEquiv y, hx_mem, e.toEquiv.apply_symm_apply y⟩
    rwa [hmap] at hy_mem
  weightSpace_ne_bot_of_mem α hα := by
    obtain ⟨x, hx0, hxw⟩ := l.weightSpace_ne_bot_of_mem α hα
    refine ⟨e.toEquiv x, fun h0 ↦ hx0 (e.toEquiv.injective (by simpa using h0)), fun u ↦ ?_⟩
    change ((V₂.va.field (e.toEquiv (l.toLinearMap u)))[[0]]) (e.toEquiv x) =
      (L.form u α : ℂ) • e.toEquiv x
    rw [← e.toEquiv.map_ncoeff, hxw u, map_smul]
  exists_mem_of_weightVector μ hμ := by
    obtain ⟨y, hy0, hyw⟩ := hμ
    refine l.exists_mem_of_weightVector μ
      ⟨e.symm.toEquiv y, fun h0 ↦ hy0 (e.symm.toEquiv.injective (by simpa using h0)), fun u ↦ ?_⟩
    apply e.toEquiv.injective
    change e.toEquiv (((V₁.va.field (l.toLinearMap u))[[0]]) (e.symm.toEquiv y)) =
      e.toEquiv (μ u • e.symm.toEquiv y)
    rw [e.toEquiv.map_ncoeff, map_smul, HolomorphicC24VOA.Iso.symm_apply,
      e.toEquiv.apply_symm_apply]
    exact hyw u
  map_apply u := by
    change ((e.symm.trans φ).trans e).toEquiv (e.toEquiv (l.toLinearMap u)) =
      e.toEquiv (l.toLinearMap (τ u))
    simp only [HolomorphicC24VOA.Iso.trans_apply, HolomorphicC24VOA.Iso.symm_apply,
      e.toEquiv.symm_apply_apply, l.map_apply]

/-- Evaluation formula for the transported Cartan embedding `LatticeIsometryLift.mapIso`. -/
theorem LatticeIsometryLift.mapIso_apply {W : Type*} [AddCommGroup W] [Module ℚ W]
    {L : IntegralLattice W} {V₁ V₂ : HolomorphicC24VOA}
    {τ : Isometry L L} {φ : HolomorphicC24VOA.Iso V₁ V₁}
    (l : LatticeIsometryLift L V₁.va V₁.wt τ φ.toEquiv) (e : HolomorphicC24VOA.Iso V₁ V₂)
    (u : W) :
    (l.mapIso e).toLinearMap u = e.toEquiv (l.toLinearMap u) := by
  dsimp only [mapIso]
  rfl

private def LatticeIsometryLift.conjIsometry {W V : Type*} [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℂ V] {L : IntegralLattice W} {va : FormalVertexAxioms ℂ V}
    {wt : ℤ → Submodule ℂ V} {τ : Isometry L L} {φ : FormalVertexEquiv va va}
    (l : LatticeIsometryLift L va wt τ φ) (σ : Isometry L L) :
    LatticeIsometryLift L va wt (σ * τ * σ⁻¹) φ where
  toLinearMap := l.toLinearMap.comp σ.symm.toLinearEquiv.toLinearMap
  map_mem_wt_one u := l.map_mem_wt_one (σ.symm u)
  ncoeff_zero_eq_zero u v := l.ncoeff_zero_eq_zero (σ.symm u) (σ.symm v)
  ncoeff_one_eq_form u v := by
    change ((va.field (l.toLinearMap (σ.symm u)))[[1]]) (l.toLinearMap (σ.symm v)) =
      (L.form u v : ℂ) • va.vacuum
    rw [l.ncoeff_one_eq_form, σ.symm.map_app]
  mem_span_of_comm x hx hcomm := by
    have hcomm' : ∀ u : W, ((va.field (l.toLinearMap u))[[0]]) x = 0 := fun u ↦ by
      have h := hcomm (σ u)
      change ((va.field (l.toLinearMap (σ.symm (σ u))))[[0]]) x = 0 at h
      rwa [σ.symm_apply_apply] at h
    have hx' := l.mem_span_of_comm x hx hcomm'
    have hrange : Set.range (l.toLinearMap.comp σ.symm.toLinearEquiv.toLinearMap) =
        Set.range l.toLinearMap := by
      ext z
      constructor
      · rintro ⟨u, rfl⟩; exact ⟨σ.symm u, rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨σ u, by change l.toLinearMap (σ.symm (σ u)) = _; rw [σ.symm_apply_apply]⟩
    rwa [hrange]
  weightSpace_ne_bot_of_mem α hα := by
    have hα' : σ.symm α ∈ L.carrier := (σ.symm.apply_mem_carrier_iff α).mpr hα
    obtain ⟨x, hx0, hxw⟩ := l.weightSpace_ne_bot_of_mem (σ.symm α) hα'
    refine ⟨x, hx0, fun u ↦ ?_⟩
    change ((va.field (l.toLinearMap (σ.symm u)))[[0]]) x = (L.form u α : ℂ) • x
    rw [hxw (σ.symm u), σ.symm.map_app]
  exists_mem_of_weightVector μ hμ := by
    obtain ⟨x, hx0, hxw⟩ := hμ
    let μ' : W →ₛₗ[Rat.castHom ℂ] ℂ := μ.comp σ.toLinearEquiv.toLinearMap
    have hxw' : ∀ u : W, ((va.field (l.toLinearMap u))[[0]]) x = μ' u • x := fun u ↦ by
      have h := hxw (σ u)
      change ((va.field (l.toLinearMap (σ.symm (σ u))))[[0]]) x = μ (σ u) • x at h
      rwa [σ.symm_apply_apply] at h
    obtain ⟨γ, hγ, hμγ⟩ := l.exists_mem_of_weightVector μ' ⟨x, hx0, hxw'⟩
    refine ⟨σ γ, (σ.apply_mem_carrier_iff γ).mpr hγ, fun u ↦ ?_⟩
    have h := hμγ (σ.symm u)
    change μ (σ (σ.symm u)) = (L.form (σ.symm u) γ : ℂ) at h
    rw [σ.apply_symm_apply] at h
    have hf : L.form (σ.symm u) γ = L.form u (σ γ) := by
      have h2 := σ.map_app (σ.symm u) γ
      rw [σ.apply_symm_apply] at h2
      exact h2.symm
    rwa [hf] at h
  map_apply u := by
    change φ (l.toLinearMap (σ.symm u)) = l.toLinearMap (σ.symm ((σ * τ * σ⁻¹) u))
    rw [l.map_apply, Isometry.mul_apply, Isometry.mul_apply, Isometry.inv_apply,
      σ.symm_apply_apply]

private lemma gramMatrix_det_ne_zero {n : ℕ} {L : IntegralLattice (Fin n → ℚ)}
    (hpos : L.IsPosDef) :
    (Matrix.of fun i j : Fin n ↦ L.form (Pi.single i 1) (Pi.single j 1)).det ≠ 0 := by
  set G : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j : Fin n ↦ L.form (Pi.single i 1) (Pi.single j 1)
  have hmul : ∀ v w : Fin n → ℚ, dotProduct v (G.mulVec w) = L.form v w := by
    intro v w
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℚ) := by ext k; simp [Pi.single_apply]
    have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : ℚ) := by ext k; simp [Pi.single_apply]
    conv_rhs => rw [hv, hw]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, G, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hinj : Function.Injective G.mulVec := by
    intro v₁ v₂ h
    have h0 : L.form (v₁ - v₂) (v₁ - v₂) = 0 := by
      rw [← hmul, Matrix.mulVec_sub, h, sub_self, dotProduct_zero]
    by_contra hne
    exact (ne_of_gt (hpos (v₁ - v₂) (sub_ne_zero.mpr hne))) h0
  intro hdet
  obtain ⟨v, hv0, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv0 (hinj (by simpa using hGv))

private def complexifyCartan {n : ℕ} {L : IntegralLattice (Fin n → ℚ)} {V : HolomorphicC24VOA}
    (ι : LatticeCartanEmbedding L V.va V.wt) : (Fin n → ℂ) →ₗ[ℂ] V.wt 1 where
  toFun v := ∑ i : Fin n, v i • ⟨ι.toLinearMap (Pi.single i 1), ι.map_mem_wt_one _⟩
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
    smul_smul]

private lemma complexifyCartan_rat {n : ℕ} {L : IntegralLattice (Fin n → ℚ)}
    {V : HolomorphicC24VOA} (ι : LatticeCartanEmbedding L V.va V.wt) (u : Fin n → ℚ) :
    (complexifyCartan ι (fun i ↦ (u i : ℂ)) : V) = ι.toLinearMap u := by
  have hu : u = ∑ i : Fin n, u i • Pi.single i (1 : ℚ) := by ext k; simp [Pi.single_apply]
  conv_rhs => rw [hu, map_sum]
  change (∑ i : Fin n, (u i : ℂ) • (⟨ι.toLinearMap (Pi.single i 1), ι.map_mem_wt_one _⟩ :
      V.wt 1) : V.wt 1) = ∑ i : Fin n, ι.toLinearMap (u i • Pi.single i 1)
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.coe_smul, ι.toLinearMap.map_smulₛₗ]
  rfl

private lemma complexifyCartan_injective {n : ℕ} {L : IntegralLattice (Fin n → ℚ)}
    {V : HolomorphicC24VOA} (ι : LatticeCartanEmbedding L V.va V.wt) (hpos : L.IsPosDef) :
    Function.Injective (complexifyCartan ι) := by
  set G : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j : Fin n ↦ L.form (Pi.single i 1) (Pi.single j 1)
  set GC : Matrix (Fin n) (Fin n) ℂ := G.map (Rat.castHom ℂ)
  have hdet : GC.det ≠ 0 := by
    have hmap : GC.det = (Rat.castHom ℂ) G.det := (RingHom.map_det (Rat.castHom ℂ) G).symm
    rw [hmap, Rat.coe_castHom]
    exact Rat.cast_ne_zero.mpr (gramMatrix_det_ne_zero hpos)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hhv : ((complexifyCartan ι v : V.wt 1) : V) = 0 := congrArg Subtype.val hv
  have hGv : GC.mulVec v = 0 := by
    ext i
    have h1 := congrArg (fun x : V ↦ ((V.va.field (ι.toLinearMap (Pi.single i 1)))[[1]]) x) hhv
    rw [map_zero] at h1
    have hvsum : ((complexifyCartan ι v : V.wt 1) : V) =
        ∑ j : Fin n, v j • ι.toLinearMap (Pi.single j 1) := by simp [complexifyCartan]
    rw [hvsum] at h1
    simp only [map_sum, map_smul, ι.ncoeff_one_eq_form, smul_smul, ← Finset.sum_smul] at h1
    have hcoeff : (∑ j : Fin n, v j * (L.form (Pi.single i 1) (Pi.single j 1) : ℂ)) = 0 :=
      (smul_eq_zero.mp h1).resolve_right (vacuum_ne_zero_of_holomorphicC24 V)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, GC, G, Matrix.map_apply, Matrix.of_apply,
      Rat.coe_castHom]
    convert hcoeff using 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hmul : GC⁻¹ * GC = 1 := Matrix.nonsing_inv_mul GC (isUnit_iff_ne_zero.mpr hdet)
  calc v = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec v := (Matrix.one_mulVec v).symm
    _ = (GC⁻¹ * GC).mulVec v := by rw [hmul]
    _ = GC⁻¹.mulVec (GC.mulVec v) := (Matrix.mulVec_mulVec v GC⁻¹ GC).symm
    _ = 0 := by rw [hGv, Matrix.mulVec_zero]

/-- Under standard Lean axioms, if a positive-definite integral lattice `L` of rank `n` admits a
Cartan embedding into a strongly regular holomorphic $c = 24$ VOA `V` whose weight-$1$ Lie algebra
is abelian, then `Module.finrank ℂ (V.wt 1) = n`. -/
theorem LatticeCartanEmbedding.finrank_wt_one_eq_of_not_hasNonAbelianWeightOne {n : ℕ}
    {L : IntegralLattice (Fin n → ℚ)} {V : HolomorphicC24VOA}
    (ι : LatticeCartanEmbedding L V.va V.wt) (hpos : L.IsPosDef)
    (hab : ¬ V.HasNonAbelianWeightOne) :
    Module.finrank ℂ (V.wt 1) = n := by
  have hinj : Function.Injective (complexifyCartan ι) := complexifyCartan_injective ι hpos
  have hsurj : Function.Surjective (complexifyCartan ι) := by
    intro x
    have hcomm : ∀ u : Fin n → ℚ, ((V.va.field (ι.toLinearMap u))[[0]]) x.1 = 0 := by
      intro u
      by_contra hne
      exact hab ⟨⟨ι.toLinearMap u, ι.map_mem_wt_one u⟩, x, hne⟩
    have hxspan : x.1 ∈ Submodule.span ℂ (Set.range ι.toLinearMap) :=
      ι.mem_span_of_comm x.1 x.2 hcomm
    have hle : Submodule.span ℂ (Set.range ι.toLinearMap) ≤
        (LinearMap.range (complexifyCartan ι)).map (V.wt 1).subtype := by
      rw [Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      refine ⟨complexifyCartan ι (fun i ↦ (u i : ℂ)), ⟨fun i ↦ (u i : ℂ), rfl⟩, ?_⟩
      exact complexifyCartan_rat ι u
    obtain ⟨y, ⟨v, hv⟩, hy⟩ := hle hxspan
    exact ⟨v, hv.trans (Subtype.ext hy)⟩
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective (complexifyCartan ι) ⟨hinj, hsurj⟩),
    Module.finrank_fin_fun]

/-- Under standard Lean axioms, on any holomorphic $c = 24$ VOA with $24$-dimensional weight-one
space (in particular `leechVOA`), any two lattice isometries `τ₁, τ₂ : Isometry L L` lifted to the
same VOA automorphism `φ` along (possibly distinct) Cartan embeddings are integrally conjugate in
`Isometry L L`. Thus `τP` cannot be swapped for a non-conjugate isometry of `L`. -/
theorem LatticeIsometryLift.exists_conj_of_finrank_wt_one
    {L : IntegralLattice (Fin 24 → ℚ)} {V : HolomorphicC24VOA}
    {τ₁ τ₂ : Isometry L L} {φ : HolomorphicC24VOA.Iso V V}
    (l₁ : LatticeIsometryLift L V.va V.wt τ₁ φ.toEquiv)
    (l₂ : LatticeIsometryLift L V.va V.wt τ₂ φ.toEquiv)
    (hpos : L.IsPosDef) (hdim : Module.finrank ℂ (V.wt 1) = 24) :
    ∃ σ : Isometry L L, τ₂ = σ⁻¹ * τ₁ * σ := by
  have : Module.Finite ℂ (V.wt 1) :=
    V.isHolomorphic.isCFTTypeVOA.isGradingRestricted.finiteDim 1
  have hfr : Module.finrank ℂ (Fin 24 → ℂ) = Module.finrank ℂ (V.wt 1) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hdim]
  let mkEqv : LatticeCartanEmbedding L V.va V.wt → (Fin 24 → ℂ) ≃ₗ[ℂ] V.wt 1 := fun ι ↦
    LinearEquiv.ofBijective (complexifyCartan ι)
      ⟨complexifyCartan_injective ι hpos,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp
          (complexifyCartan_injective ι hpos)⟩
  let e₁ := mkEqv l₁.toLatticeCartanEmbedding
  let e₂ := mkEqv l₂.toLatticeCartanEmbedding
  let A : (Fin 24 → ℂ) ≃ₗ[ℂ] (Fin 24 → ℂ) := e₂.trans e₁.symm
  set G : Matrix (Fin 24) (Fin 24) ℚ :=
    Matrix.of fun i j : Fin 24 ↦ L.form (Pi.single i 1) (Pi.single j 1)
  set GC : Matrix (Fin 24) (Fin 24) ℂ := G.map (Rat.castHom ℂ)
  have hdetGC : GC.det ≠ 0 := by
    have hmap : GC.det = (Rat.castHom ℂ) G.det := (RingHom.map_det (Rat.castHom ℂ) G).symm
    rw [hmap, Rat.coe_castHom]
    exact Rat.cast_ne_zero.mpr (gramMatrix_det_ne_zero hpos)
  have hcoe_cc : ∀ (ι : LatticeCartanEmbedding L V.va V.wt) (v : Fin 24 → ℂ),
      ((complexifyCartan ι v : V.wt 1) : V) = ∑ i : Fin 24, v i • ι.toLinearMap (Pi.single i 1) :=
    fun ι v ↦ by simp [complexifyCartan]
  have hform_c : ∀ (ι : LatticeCartanEmbedding L V.va V.wt) (v w : Fin 24 → ℂ),
      ((V.va.field (complexifyCartan ι v : V))[[1]]) (complexifyCartan ι w : V) =
        dotProduct v (GC.mulVec w) • V.va.vacuum := by
    intro ι v w
    rw [hcoe_cc, hcoe_cc]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, ι.ncoeff_one_eq_form, smul_smul, dotProduct, Matrix.mulVec, GC, G,
      Matrix.map_apply, Matrix.of_apply, Rat.coe_castHom, Finset.mul_sum, Finset.sum_smul,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ring
  have hA_form : ∀ v w : Fin 24 → ℂ,
      dotProduct (A v) (GC.mulVec (A w)) = dotProduct v (GC.mulVec w) := by
    intro v w
    have h1 : (e₁ (A v) : V) = (e₂ v : V) := congrArg Subtype.val (e₁.apply_symm_apply (e₂ v))
    have h2 : (e₁ (A w) : V) = (e₂ w : V) := congrArg Subtype.val (e₁.apply_symm_apply (e₂ w))
    have hEq := hform_c l₁.toLatticeCartanEmbedding (A v) (A w)
    rw [show (complexifyCartan l₁.toLatticeCartanEmbedding (A v) : V) = (e₁ (A v) : V) from rfl,
      show (complexifyCartan l₁.toLatticeCartanEmbedding (A w) : V) = (e₁ (A w) : V) from rfl,
      h1, h2] at hEq
    exact smul_left_injective ℂ (vacuum_ne_zero_of_holomorphicC24 V)
      (hEq.symm.trans (hform_c l₂.toLatticeCartanEmbedding v w))
  have hrat_form : ∀ u w : Fin 24 → ℚ,
      dotProduct (fun i ↦ (u i : ℂ)) (GC.mulVec (fun j ↦ (w j : ℂ))) = (L.form u w : ℂ) := by
    intro u w
    have h1 := hform_c l₁.toLatticeCartanEmbedding (fun i ↦ (u i : ℂ)) (fun j ↦ (w j : ℂ))
    rw [complexifyCartan_rat, complexifyCartan_rat, l₁.ncoeff_one_eq_form] at h1
    exact smul_left_injective ℂ (vacuum_ne_zero_of_holomorphicC24 V) h1.symm
  have hmem_dir : ∀ (ι₁ ι₂ : LatticeCartanEmbedding L V.va V.wt),
      ∀ α ∈ L.carrier, ∃ γ ∈ L.carrier,
        ((mkEqv ι₂).trans (mkEqv ι₁).symm) (fun i ↦ (α i : ℂ)) = fun i ↦ (γ i : ℂ) := by
    intro ι₁ ι₂ α hα
    let B : (Fin 24 → ℂ) ≃ₗ[ℂ] (Fin 24 → ℂ) := (mkEqv ι₂).trans (mkEqv ι₁).symm
    have hB_form : ∀ v w : Fin 24 → ℂ,
        dotProduct (B v) (GC.mulVec (B w)) = dotProduct v (GC.mulVec w) := by
      intro v w
      have h1 : (complexifyCartan ι₁ (B v) : V) = complexifyCartan ι₂ v :=
        congrArg Subtype.val ((mkEqv ι₁).apply_symm_apply (mkEqv ι₂ v))
      have h2 : (complexifyCartan ι₁ (B w) : V) = complexifyCartan ι₂ w :=
        congrArg Subtype.val ((mkEqv ι₁).apply_symm_apply (mkEqv ι₂ w))
      have hEq := hform_c ι₁ (B v) (B w)
      rw [h1, h2] at hEq
      exact smul_left_injective ℂ (vacuum_ne_zero_of_holomorphicC24 V)
        (hEq.symm.trans (hform_c ι₂ v w))
    obtain ⟨x, hx0, hxw⟩ := ι₂.weightSpace_ne_bot_of_mem α hα
    have hxw_c : ∀ v : Fin 24 → ℂ,
        ((V.va.field (mkEqv ι₂ v : V))[[0]]) x =
          dotProduct v (GC.mulVec (fun j ↦ (α j : ℂ))) • x := by
      intro v
      change ((V.va.field (complexifyCartan ι₂ v : V))[[0]]) x = _
      rw [hcoe_cc]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, hxw, smul_smul, ← Finset.sum_smul]
      congr 1
      simp only [dotProduct, Matrix.mulVec, GC, G, Matrix.map_apply, Matrix.of_apply,
        Rat.coe_castHom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hα_sum : α = ∑ j : Fin 24, α j • Pi.single j (1 : ℚ) := by ext k; simp [Pi.single_apply]
      conv_lhs => rw [hα_sum, map_sum]
      simp only [map_smul, Rat.cast_sum, Rat.cast_mul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    let μ : (Fin 24 → ℚ) →ₛₗ[Rat.castHom ℂ] ℂ :=
      { toFun := fun u ↦ dotProduct (fun i ↦ (u i : ℂ)) (GC.mulVec (B (fun j ↦ (α j : ℂ))))
        map_add' := fun u₁ u₂ ↦ by
          simp only [Pi.add_apply, Rat.cast_add, dotProduct, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.coe_castHom, dotProduct,
            mul_assoc, ← Finset.mul_sum] }
    have hμx : ∀ u : Fin 24 → ℚ, ((V.va.field (ι₁.toLinearMap u))[[0]]) x = μ u • x := by
      intro u
      have hu_eq : (mkEqv ι₂ (B.symm (fun i ↦ (u i : ℂ))) : V) = ι₁.toLinearMap u := by
        have := congrArg Subtype.val
          ((mkEqv ι₁).apply_symm_apply (mkEqv ι₂ (B.symm (fun i ↦ (u i : ℂ)))))
        change (mkEqv ι₁ (B (B.symm (fun i ↦ (u i : ℂ)))) : V) = _ at this
        rw [B.apply_symm_apply] at this
        exact this.symm.trans (complexifyCartan_rat ι₁ u)
      rw [← hu_eq, hxw_c]
      have hf := hB_form (B.symm (fun i ↦ (u i : ℂ))) (fun j ↦ (α j : ℂ))
      rw [B.apply_symm_apply] at hf
      rw [← hf]; rfl
    obtain ⟨γ, hγ, hμγ⟩ := ι₁.exists_mem_of_weightVector μ ⟨x, hx0, hμx⟩
    refine ⟨γ, hγ, ?_⟩
    have hdiff : GC.mulVec (B (fun j ↦ (α j : ℂ)) - fun j ↦ (γ j : ℂ)) = 0 := by
      ext i
      have hi := hμγ (Pi.single i 1)
      have hsingle : (fun k : Fin 24 ↦ (((Pi.single i (1 : ℚ) : Fin 24 → ℚ) k : ℚ) : ℂ)) =
          Pi.single i 1 := by ext k; by_cases hk : k = i <;> simp [hk]
      have hL : μ (Pi.single i 1) = (GC.mulVec (B (fun j ↦ (α j : ℂ)))) i := by
        change dotProduct (fun k ↦ (((Pi.single i (1 : ℚ) : Fin 24 → ℚ) k : ℚ) : ℂ)) _ = _
        rw [hsingle, single_dotProduct, one_mul]
      have hR : (L.form (Pi.single i 1) γ : ℂ) = (GC.mulVec (fun j ↦ (γ j : ℂ))) i := by
        rw [← hrat_form, hsingle, single_dotProduct, one_mul]
      rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      exact hL.symm.trans (hi.trans hR)
    have hmul : GC⁻¹ * GC = 1 := Matrix.nonsing_inv_mul GC (isUnit_iff_ne_zero.mpr hdetGC)
    have hsub0 : B (fun j ↦ (α j : ℂ)) - (fun j ↦ (γ j : ℂ)) = 0 := by
      calc B (fun j ↦ (α j : ℂ)) - (fun j ↦ (γ j : ℂ))
          = (1 : Matrix (Fin 24) (Fin 24) ℂ).mulVec _ := (Matrix.one_mulVec _).symm
        _ = (GC⁻¹ * GC).mulVec _ := by rw [hmul]
        _ = GC⁻¹.mulVec (GC.mulVec _) := (Matrix.mulVec_mulVec _ GC⁻¹ GC).symm
        _ = 0 := by rw [hdiff, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hsub0
  have hA_mem := hmem_dir l₁.toLatticeCartanEmbedding l₂.toLatticeCartanEmbedding
  have hAsymm_mem : ∀ α ∈ L.carrier,
      ∃ γ ∈ L.carrier, A.symm (fun i ↦ (α i : ℂ)) = fun i ↦ (γ i : ℂ) :=
    hmem_dir l₂.toLatticeCartanEmbedding l₁.toLatticeCartanEmbedding
  let rc : (Fin 24 → ℚ) → (Fin 24 → ℂ) := fun u i ↦ (u i : ℂ)
  have hrc_zero : rc 0 = 0 := by ext i; simp [rc]
  have hrc_add : ∀ x y, rc (x + y) = rc x + rc y := fun x y ↦ by ext i; simp [rc]
  have hrc_smul : ∀ (c : ℚ) x, rc (c • x) = (c : ℂ) • rc x := fun c x ↦ by ext i; simp [rc]
  have hrc_inj : Function.Injective rc := fun u v huv ↦ by
    ext i; exact Rat.cast_injective (congrFun huv i)
  have hrat_of_mem : ∀ (T : (Fin 24 → ℂ) →ₗ[ℂ] (Fin 24 → ℂ)),
      (∀ α ∈ L.carrier, ∃ γ ∈ L.carrier, T (rc α) = rc γ) →
      ∀ u : Fin 24 → ℚ, ∃ w : Fin 24 → ℚ, T (rc u) = rc w := by
    intro T hT u
    have hu : u ∈ Submodule.span ℚ (L.carrier : Set (Fin 24 → ℚ)) := by
      rw [L.isFullLattice.span_eq_top]; trivial
    refine Submodule.span_induction (p := fun u _ ↦ ∃ w, T (rc u) = rc w)
      (fun α hα ↦ let ⟨γ, _, hγ⟩ := hT α hα; ⟨γ, hγ⟩)
      ⟨0, by rw [hrc_zero, map_zero]⟩
      (fun x y _ _ ⟨wx, hwx⟩ ⟨wy, hwy⟩ ↦ ⟨wx + wy, by rw [hrc_add, map_add, hwx, hwy, ← hrc_add]⟩)
      (fun c x _ ⟨wx, hwx⟩ ↦ ⟨c • wx, by rw [hrc_smul, map_smul, hwx, ← hrc_smul]⟩) hu
  choose f hf' using hrat_of_mem A.toLinearMap hA_mem
  choose g hg' using hrat_of_mem A.symm.toLinearMap hAsymm_mem
  have hf : ∀ u, A (rc u) = rc (f u) := hf'
  have hg : ∀ u, A.symm (rc u) = rc (g u) := hg'
  let σLin : (Fin 24 → ℚ) ≃ₗ[ℚ] (Fin 24 → ℚ) :=
    { toFun := f, invFun := g
      left_inv := fun u ↦ hrc_inj <| by rw [← hg, ← hf, A.symm_apply_apply]
      right_inv := fun u ↦ hrc_inj <| by rw [← hf, ← hg, A.apply_symm_apply]
      map_add' := fun u₁ u₂ ↦ hrc_inj <| by rw [← hf, hrc_add, map_add, hf, hf, ← hrc_add]
      map_smul' := fun c u ↦ hrc_inj <| by
        dsimp only [RingHom.id_apply]; rw [← hf, hrc_smul, map_smul, hf, ← hrc_smul] }
  let σ : Isometry L L :=
    { toIsometryEquiv :=
        { toLinearEquiv := σLin
          map_app' := fun u v ↦ Rat.cast_injective <| by
            rw [← hrat_form, ← hrat_form]
            change dotProduct (rc (f u)) (GC.mulVec (rc (f v))) = _
            rw [← hf, ← hf, hA_form] }
      map_carrier := by
        apply le_antisymm
        · rintro y ⟨α, hα, rfl⟩
          obtain ⟨γ, hγ, hAγ⟩ := hA_mem α hα
          have hEq : f α = γ := hrc_inj ((hf α).symm.trans hAγ)
          change f α ∈ L.carrier; rwa [hEq]
        · intro α hα
          obtain ⟨γ, hγ, hAγ⟩ := hAsymm_mem α hα
          refine ⟨γ, hγ, ?_⟩
          change f γ = α
          exact hrc_inj (by rw [← hf]; dsimp only [rc]; rw [← hAγ, A.apply_symm_apply]) }
  refine ⟨σ, ?_⟩
  have hinj₁ := l₁.toLatticeCartanEmbedding.injective hpos (vacuum_ne_zero_of_holomorphicC24 V)
  have hσ_emb : ∀ u : Fin 24 → ℚ, l₁.toLinearMap (σ u) = l₂.toLinearMap u := fun u ↦ by
    rw [← complexifyCartan_rat l₁.toLatticeCartanEmbedding (σ u),
      ← complexifyCartan_rat l₂.toLatticeCartanEmbedding u]
    change (e₁ (rc (f u)) : V) = (e₂ (rc u) : V)
    rw [← hf]
    exact congrArg Subtype.val (e₁.apply_symm_apply (e₂ (rc u)))
  apply Isometry.ext
  intro u
  rw [Isometry.mul_apply, Isometry.mul_apply, Isometry.inv_apply]
  apply σ.injective
  change σ (τ₂ u) = σ (σ.symm (τ₁ (σ u)))
  rw [σ.apply_symm_apply]
  apply hinj₁
  rw [hσ_emb, ← l₂.map_apply, ← hσ_emb, l₁.map_apply]

/-! ### 3. Structural cyclic-orbifold specification for lattice VOAs -/

/-- A strongly regular holomorphic $c = 24$ VOA `W` satisfies the **lattice cyclic-orbifold
specification** `IsLatticeCyclicOrbifold L V₀ τ β ord W` for an integral lattice
`L : IntegralLattice (Fin n → ℚ)`, a lattice VOA `V₀`, an isometry `τ : Isometry L L`, a shift
vector `β : Fin n → ℚ`, and a positive order `ord` when there exist:
* an automorphism `g : HolomorphicC24VOA.Iso V₀ V₀` of order `ord` lifting `τ` along a Cartan
  embedding `lift : LatticeIsometryLift L V₀.va V₀.wt τ g.toEquiv`,
* whose $d$-th power ($d = \mathrm{ord}(\tau)$) acts on every lattice weight space
  $V_0^\iota(\alpha)$ ($\alpha \in L$) by the exact scalar
  $\exp(2\pi i (d \langle \beta, \alpha \rangle + \mathbf{1}_{2 \mid d}\tfrac{1}{2}
  \langle \alpha, \tau^{d/2}\alpha \rangle))$,
* and which acts on every $\tau$-fixed minimal-weight space
  $V_0^\iota(\alpha) \cap (V_0)_{(\langle \alpha, \alpha \rangle / 2)}$ ($\alpha \in L^\tau$,
  nonempty) by the exact standard-lift shift scalar $\exp(2\pi i \langle \beta, \alpha \rangle)$;
* a dual grading automorphism `ζ : HolomorphicC24VOA.Iso W W` of order `ord` whose every
  `ord`-th root-of-unity eigenspace is nontrivial;
* a conformal equivalence `eqv : FormalVertexEquiv (fixedVOA W.va ζ.toEquiv)
  (fixedVOA V₀.va g.toEquiv)` preserving the conformal vector;
* such that no nontrivial `ζ`-eigenspace $W^{(\zeta, r)}$ ($0 < r < \mathrm{ord}$) is isomorphic
  (after transport along `eqv.symm`) as a `fixedVOA V₀.va g.toEquiv`-module to any `g`-eigenspace
  $V_0^{(g, k)}$.

In the pointed modular tensor category $\mathrm{Rep}(V_0^g) \cong H(\mathbb{Z}/\mathrm{ord}\,
\mathbb{Z})$ of a type-$0$ automorphism $g$, this Lagrangian transversality condition uniquely
selects the cyclic-orbifold simple current extension $V_0^{[\tilde{g}]}$ up to VOA isomorphism
(van Ekeren--Möller--Scheithauer 2020, Theorem 5.15). -/
def IsLatticeCyclicOrbifold {n : ℕ} (L : IntegralLattice (Fin n → ℚ))
    (V₀ : HolomorphicC24VOA) (τ : Isometry L L) (β : Fin n → ℚ) (ord : ℕ)
    (W : HolomorphicC24VOA) : Prop :=
  ∃ (g : HolomorphicC24VOA.Iso V₀ V₀)
    (lift : LatticeIsometryLift L V₀.va V₀.wt τ g.toEquiv)
    (ζ : HolomorphicC24VOA.Iso W W)
    (eqv : FormalVertexEquiv (fixedVOA W.va ζ.toEquiv) (fixedVOA V₀.va g.toEquiv)),
    orderOf g = ord ∧
    orderOf ζ = ord ∧
    eqv (fixedOmega W ζ) = fixedOmega V₀ g ∧
    (∀ r : ℕ, r < ord →
      Nontrivial (autEigenspace W.va ζ.toEquiv
        (Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / (ord : ℂ)))))) ∧
    (∀ α ∈ L.carrier, ∀ x ∈ latticeWeightSpace V₀.va L lift.toLinearMap α,
      (g ^ orderOf τ).toEquiv x =
        Complex.exp (2 * Real.pi * Complex.I *
          (((orderOf τ : ℚ) * L.form β α +
            if Even (orderOf τ) then
              L.form α ((τ ^ (orderOf τ / 2)) α) / 2
            else 0 : ℚ) : ℂ)) • x) ∧
    (∀ α ∈ L.carrier, τ α = α → ∀ k : ℤ, L.form α α = (2 * k : ℚ) →
      (∃ x : V₀, x ≠ 0 ∧ x ∈ latticeWeightSpace V₀.va L lift.toLinearMap α ∧ x ∈ V₀.wt k) ∧
      ∀ x ∈ latticeWeightSpace V₀.va L lift.toLinearMap α, x ∈ V₀.wt k →
        g.toEquiv x = Complex.exp (2 * Real.pi * Complex.I * (L.form β α : ℂ)) • x) ∧
    (∀ r : ℕ, 0 < r → r < ord → ∀ k : ℕ,
      ¬ Nonempty (FormalVertexModuleEquiv
        ((autEigenspaceModule W.va ζ.toEquiv
            (Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / (ord : ℂ))))).comap
          eqv.symm.toFormalVertexHom)
        (autEigenspaceModule V₀.va g.toEquiv
          (Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (ord : ℂ)))))))

/-- Definitional expansion of `IsLatticeCyclicOrbifold`. -/
theorem isLatticeCyclicOrbifold_iff {n : ℕ} (L : IntegralLattice (Fin n → ℚ))
    (V₀ : HolomorphicC24VOA) (τ : Isometry L L) (β : Fin n → ℚ) (ord : ℕ)
    (W : HolomorphicC24VOA) :
    IsLatticeCyclicOrbifold L V₀ τ β ord W ↔
      ∃ (g : HolomorphicC24VOA.Iso V₀ V₀)
        (lift : LatticeIsometryLift L V₀.va V₀.wt τ g.toEquiv)
        (ζ : HolomorphicC24VOA.Iso W W)
        (eqv : FormalVertexEquiv (fixedVOA W.va ζ.toEquiv) (fixedVOA V₀.va g.toEquiv)),
        orderOf g = ord ∧
        orderOf ζ = ord ∧
        eqv (fixedOmega W ζ) = fixedOmega V₀ g ∧
        (∀ r : ℕ, r < ord →
          Nontrivial (autEigenspace W.va ζ.toEquiv
            (Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / (ord : ℂ)))))) ∧
        (∀ α ∈ L.carrier, ∀ x ∈ latticeWeightSpace V₀.va L lift.toLinearMap α,
          (g ^ orderOf τ).toEquiv x =
            Complex.exp (2 * Real.pi * Complex.I *
              (((orderOf τ : ℚ) * L.form β α +
                if Even (orderOf τ) then
                  L.form α ((τ ^ (orderOf τ / 2)) α) / 2
                else 0 : ℚ) : ℂ)) • x) ∧
        (∀ α ∈ L.carrier, τ α = α → ∀ k : ℤ, L.form α α = (2 * k : ℚ) →
          (∃ x : V₀, x ≠ 0 ∧ x ∈ latticeWeightSpace V₀.va L lift.toLinearMap α ∧ x ∈ V₀.wt k) ∧
          ∀ x ∈ latticeWeightSpace V₀.va L lift.toLinearMap α, x ∈ V₀.wt k →
            g.toEquiv x = Complex.exp (2 * Real.pi * Complex.I * (L.form β α : ℂ)) • x) ∧
        (∀ r : ℕ, 0 < r → r < ord → ∀ k : ℕ,
          ¬ Nonempty (FormalVertexModuleEquiv
            ((autEigenspaceModule W.va ζ.toEquiv
                (Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / (ord : ℂ))))).comap
              eqv.symm.toFormalVertexHom)
            (autEigenspaceModule V₀.va g.toEquiv
              (Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (ord : ℂ))))))) :=
  Iff.rfl

/-- Under standard Lean axioms, any order-`1` cyclic orbifold of `V₀` is isomorphic to `V₀`. -/
theorem IsLatticeCyclicOrbifold.isIso_of_order_one {n : ℕ} {L : IntegralLattice (Fin n → ℚ)}
    {V₀ W : HolomorphicC24VOA} {τ : Isometry L L} {β : Fin n → ℚ}
    (h : IsLatticeCyclicOrbifold L V₀ τ β 1 W) :
    W.IsIso V₀ := by
  obtain ⟨g, _, ζ, eqv, hg1, hζ1, hω, -⟩ := h
  exact holomorphicC24VOA_isIso_of_fixedVOA_one_equiv (orderOf_eq_one_iff.mp hζ1)
    (orderOf_eq_one_iff.mp hg1) eqv hω

/-- Under standard Lean axioms, for a positive-definite lattice `L`, the lattice isometry order
`orderOf τ` divides the cyclic-orbifold order `ord`. -/
theorem IsLatticeCyclicOrbifold.orderOf_dvd {n : ℕ} {L : IntegralLattice (Fin n → ℚ)}
    {V₀ W : HolomorphicC24VOA} {τ : Isometry L L} {β : Fin n → ℚ} {ord : ℕ}
    (hpos : L.IsPosDef) (h : IsLatticeCyclicOrbifold L V₀ τ β ord W) :
    orderOf τ ∣ ord := by
  obtain ⟨g, lift, _, _, hg, -⟩ := h
  rw [← hg]
  exact lift.orderOf_dvd hpos

/-- Under standard Lean axioms, `IsLatticeCyclicOrbifold` is invariant under VOA isomorphism of the
orbifold `W`. -/
theorem IsLatticeCyclicOrbifold.of_isIso {n : ℕ} {L : IntegralLattice (Fin n → ℚ)}
    {V₀ W W' : HolomorphicC24VOA} {τ : Isometry L L} {β : Fin n → ℚ} {ord : ℕ}
    (h : IsLatticeCyclicOrbifold L V₀ τ β ord W) (hiso : W.IsIso W') :
    IsLatticeCyclicOrbifold L V₀ τ β ord W' := by
  obtain ⟨e⟩ := hiso
  obtain ⟨g, lift, ζ, eqv, hg, hζ, hω, hnt, hpow, hfix, htrans⟩ := h
  let ζ' : HolomorphicC24VOA.Iso W' W' := (e.symm.trans ζ).trans e
  have hordζ' : orderOf ζ' = ord := (fixedVOAEquiv_of_iso e ζ).1.trans hζ
  let eqv₁ : FormalVertexEquiv (fixedVOA W.va ζ.toEquiv) (fixedVOA W'.va ζ'.toEquiv) :=
    fixedVOAEquivOfIso e ζ
  have hω₁ : eqv₁ (fixedOmega W ζ) = fixedOmega W' ζ' := Subtype.ext e.map_omega
  let eqv' : FormalVertexEquiv (fixedVOA W'.va ζ'.toEquiv) (fixedVOA V₀.va g.toEquiv) :=
    eqv₁.symm.trans eqv
  refine ⟨g, lift, ζ', eqv', hg, hordζ', ?_, ?_, hpow, hfix, ?_⟩
  · rw [FormalVertexEquiv.trans_apply, ← hω₁, FormalVertexEquiv.symm_apply_apply, hω]
  · intro r hr
    let meqv := autEigenspaceModuleEquivOfIso e ζ
      (Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / (ord : ℂ))))
    obtain ⟨x, y, hxy⟩ := (hnt r hr).exists_pair_ne
    exact ⟨⟨meqv x, meqv y, fun hEq ↦ hxy (meqv.injective hEq)⟩⟩
  · intro r hr0 hr k ⟨heqv'⟩
    let μ := Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / (ord : ℂ)))
    let ν := Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (ord : ℂ)))
    let meqv := autEigenspaceModuleEquivOfIso e ζ μ
    let eLin : autEigenspace W.va ζ.toEquiv μ ≃ₗ[ℂ] autEigenspace V₀.va g.toEquiv ν :=
      meqv.toLinearEquiv.trans heqv'.toLinearEquiv
    refine htrans r hr0 hr k ⟨⟨eLin, fun a m u ↦ ?_⟩⟩
    change heqv' (meqv (((((autEigenspaceModule W.va ζ.toEquiv μ).comap
      eqv.symm.toFormalVertexHom).field a)[[m]]) u)) =
      (((autEigenspaceModule V₀.va g.toEquiv ν).field a)[[m]]) (heqv' (meqv u))
    rw [FormalVertexModule.comap_field_apply]
    have h1 := meqv.map_ncoeff (eqv.symm.toFormalVertexHom a) m u
    have h2 := heqv'.map_ncoeff a m (meqv u)
    rw [FormalVertexModule.comap_field_apply] at h1 h2
    have ha : eqv'.symm.toFormalVertexHom a =
        eqv₁.toFormalVertexHom (eqv.symm.toFormalVertexHom a) := by
      simp only [FormalVertexEquiv.coe_toFormalVertexHom]
      apply eqv'.injective
      change eqv' (eqv'.symm a) = eqv' (eqv₁ (eqv.symm a))
      rw [FormalVertexEquiv.apply_symm_apply]
      dsimp only [eqv']
      rw [FormalVertexEquiv.trans_apply, FormalVertexEquiv.symm_apply_apply,
        FormalVertexEquiv.apply_symm_apply]
    rw [ha] at h2
    exact (congrArg heqv' h1).trans h2

/-- Under standard Lean axioms, `IsLatticeCyclicOrbifold` is invariant under VOA isomorphism of the
base lattice VOA `V₀`. -/
theorem IsLatticeCyclicOrbifold.of_base_isIso {n : ℕ} {L : IntegralLattice (Fin n → ℚ)}
    {V₀ V₀' W : HolomorphicC24VOA} {τ : Isometry L L} {β : Fin n → ℚ} {ord : ℕ}
    (h : IsLatticeCyclicOrbifold L V₀ τ β ord W) (hiso : V₀.IsIso V₀') :
    IsLatticeCyclicOrbifold L V₀' τ β ord W := by
  obtain ⟨e⟩ := hiso
  obtain ⟨g, lift, ζ, eqv, hg, hζ, hω, hnt, hpow, hfix, htrans⟩ := h
  let g' : HolomorphicC24VOA.Iso V₀' V₀' := (e.symm.trans g).trans e
  have hordg' : orderOf g' = ord := (fixedVOAEquiv_of_iso e g).1.trans hg
  let eqv₁ : FormalVertexEquiv (fixedVOA V₀.va g.toEquiv) (fixedVOA V₀'.va g'.toEquiv) :=
    fixedVOAEquivOfIso e g
  have hω₁ : eqv₁ (fixedOmega V₀ g) = fixedOmega V₀' g' := Subtype.ext e.map_omega
  let eqv' : FormalVertexEquiv (fixedVOA W.va ζ.toEquiv) (fixedVOA V₀'.va g'.toEquiv) :=
    eqv.trans eqv₁
  have hpow_conj : ∀ m : ℕ, g' ^ m = (e.symm.trans (g ^ m)).trans e := by
    intro m
    induction m with
    | zero =>
      ext x
      simp only [pow_zero, HolomorphicC24VOA.Iso.one_apply, HolomorphicC24VOA.Iso.trans_apply,
        HolomorphicC24VOA.Iso.symm_apply, e.toEquiv.apply_symm_apply]
    | succ m ih =>
      ext x
      rw [pow_succ', HolomorphicC24VOA.Iso.mul_apply, ih, pow_succ']
      simp only [g', HolomorphicC24VOA.Iso.trans_apply, HolomorphicC24VOA.Iso.symm_apply,
        HolomorphicC24VOA.Iso.mul_apply, e.toEquiv.symm_apply_apply]
  have hws_pre : ∀ (α : Fin n → ℚ) (y : V₀'),
      y ∈ latticeWeightSpace V₀'.va L (lift.mapIso e).toLinearMap α →
      e.symm.toEquiv y ∈ latticeWeightSpace V₀.va L lift.toLinearMap α := by
    intro α y hy
    rw [mem_latticeWeightSpace_iff] at hy ⊢
    intro u
    apply e.toEquiv.injective
    change e.toEquiv (((V₀.va.field (lift.toLinearMap u))[[0]]) (e.symm.toEquiv y)) =
      e.toEquiv ((L.form u α : ℂ) • e.symm.toEquiv y)
    rw [e.toEquiv.map_ncoeff, map_smul, HolomorphicC24VOA.Iso.symm_apply,
      e.toEquiv.apply_symm_apply, ← lift.mapIso_apply e u]
    exact hy u
  have hws_map : ∀ (α : Fin n → ℚ) (x : V₀),
      x ∈ latticeWeightSpace V₀.va L lift.toLinearMap α →
      e.toEquiv x ∈ latticeWeightSpace V₀'.va L (lift.mapIso e).toLinearMap α := by
    intro α x hx
    rw [mem_latticeWeightSpace_iff] at hx ⊢
    intro u
    rw [lift.mapIso_apply, ← e.toEquiv.map_ncoeff, hx u, map_smul]
  refine ⟨g', lift.mapIso e, ζ, eqv', hordg', hζ, ?_, hnt, ?_, ?_, ?_⟩
  · rw [FormalVertexEquiv.trans_apply, hω, hω₁]
  · intro α hα y hy
    rw [hpow_conj, HolomorphicC24VOA.Iso.trans_apply, HolomorphicC24VOA.Iso.trans_apply]
    have hact := hpow α hα (e.symm.toEquiv y) (hws_pre α y hy)
    rw [hact, map_smul, HolomorphicC24VOA.Iso.symm_apply, e.toEquiv.apply_symm_apply]
  · intro α hα hτα k hk
    obtain ⟨⟨x₀, hx₀0, hx₀w, hx₀wt⟩, hact⟩ := hfix α hα hτα k hk
    refine ⟨⟨e.toEquiv x₀, fun h0 ↦ hx₀0 (e.toEquiv.injective (by simpa using h0)),
      hws_map α x₀ hx₀w, e.map_wt_mem hx₀wt⟩, fun y hy hwt ↦ ?_⟩
    simp only [g', HolomorphicC24VOA.Iso.trans_apply]
    have hact' := hact (e.symm.toEquiv y) (hws_pre α y hy) (e.symm.map_wt_mem hwt)
    rw [hact', map_smul, HolomorphicC24VOA.Iso.symm_apply, e.toEquiv.apply_symm_apply]
  · intro r hr0 hr k ⟨heqv'⟩
    let μ := Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / (ord : ℂ)))
    let ν := Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (ord : ℂ)))
    let meqv := autEigenspaceModuleEquivOfIso e g ν
    let eLin : autEigenspace W.va ζ.toEquiv μ ≃ₗ[ℂ] autEigenspace V₀.va g.toEquiv ν :=
      heqv'.toLinearEquiv.trans meqv.symm.toLinearEquiv
    refine htrans r hr0 hr k ⟨⟨eLin, fun a m u ↦ ?_⟩⟩
    change meqv.symm (heqv' (((((autEigenspaceModule W.va ζ.toEquiv μ).comap
      eqv.symm.toFormalVertexHom).field a)[[m]]) u)) =
      (((autEigenspaceModule V₀.va g.toEquiv ν).field a)[[m]]) (meqv.symm (heqv' u))
    apply meqv.injective
    change meqv (meqv.symm (heqv' (((((autEigenspaceModule W.va ζ.toEquiv μ).comap
      eqv.symm.toFormalVertexHom).field a)[[m]]) u))) =
      meqv ((((autEigenspaceModule V₀.va g.toEquiv ν).field a)[[m]]) (meqv.symm (heqv' u)))
    rw [FormalVertexModuleEquiv.apply_symm_apply]
    have h1 := meqv.map_ncoeff a m (meqv.symm (heqv' u))
    rw [FormalVertexModuleEquiv.apply_symm_apply, FormalVertexModule.comap_field_apply] at h1
    rw [h1]
    have h2 := heqv'.map_ncoeff (eqv₁.toFormalVertexHom a) m u
    rw [FormalVertexModule.comap_field_apply] at h2 ⊢
    have ha : eqv'.symm.toFormalVertexHom (eqv₁.toFormalVertexHom a) =
        eqv.symm.toFormalVertexHom a := by
      simp only [FormalVertexEquiv.coe_toFormalVertexHom]
      apply eqv'.injective
      change eqv' (eqv'.symm (eqv₁ a)) = eqv' (eqv.symm a)
      rw [FormalVertexEquiv.apply_symm_apply]
      dsimp only [eqv']
      rw [FormalVertexEquiv.trans_apply, FormalVertexEquiv.apply_symm_apply]
    rw [ha] at h2
    exact h2

/-- Under standard Lean axioms, `IsLatticeCyclicOrbifold` is invariant under simultaneous
conjugation `(τ, β) ↦ (σ * τ * σ⁻¹, σ β)` by any lattice isometry `σ : Isometry L L`. -/
theorem IsLatticeCyclicOrbifold.conj {n : ℕ} {L : IntegralLattice (Fin n → ℚ)}
    {V₀ W : HolomorphicC24VOA} {τ : Isometry L L} {β : Fin n → ℚ} {ord : ℕ}
    (h : IsLatticeCyclicOrbifold L V₀ τ β ord W) (σ : Isometry L L) :
    IsLatticeCyclicOrbifold L V₀ (σ * τ * σ⁻¹) (σ β) ord W := by
  obtain ⟨g, lift, ζ, eqv, hg, hζ, hω, hnt, hpow, hfix, htrans⟩ := h
  have hord_conj : orderOf (σ * τ * σ⁻¹) = orderOf τ := by
    refine Nat.dvd_antisymm ?_ ?_
    · rw [orderOf_dvd_iff_pow_eq_one, conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
    · rw [orderOf_dvd_iff_pow_eq_one]
      have h1 := pow_orderOf_eq_one (σ * τ * σ⁻¹)
      rw [conj_pow] at h1
      calc τ ^ orderOf (σ * τ * σ⁻¹)
          = σ⁻¹ * (σ * τ ^ orderOf (σ * τ * σ⁻¹) * σ⁻¹) * σ := by group
        _ = σ⁻¹ * 1 * σ := by rw [h1]
        _ = 1 := by group
  have hws : ∀ α : Fin n → ℚ,
      latticeWeightSpace V₀.va L (lift.conjIsometry σ).toLinearMap α =
        latticeWeightSpace V₀.va L lift.toLinearMap (σ.symm α) := fun α ↦ by
    ext x
    simp only [mem_latticeWeightSpace_iff]
    constructor
    · intro hx u
      have hu := hx (σ u)
      change ((V₀.va.field (lift.toLinearMap (σ.symm (σ u))))[[0]]) x =
        (L.form (σ u) α : ℂ) • x at hu
      rw [σ.symm_apply_apply] at hu
      have hf : L.form (σ u) α = L.form u (σ.symm α) := by
        have h1 := σ.map_app u (σ.symm α)
        rwa [σ.apply_symm_apply] at h1
      rwa [hf] at hu
    · intro hx u
      change ((V₀.va.field (lift.toLinearMap (σ.symm u)))[[0]]) x = (L.form u α : ℂ) • x
      rw [hx (σ.symm u), σ.symm.map_app]
  refine ⟨g, lift.conjIsometry σ, ζ, eqv, hg, hζ, hω, hnt, ?_, ?_, htrans⟩
  · intro α hα x hx
    rw [hws] at hx
    have hα' : σ.symm α ∈ L.carrier := (σ.symm.apply_mem_carrier_iff α).mpr hα
    have h1 := hpow (σ.symm α) hα' x hx
    rw [hord_conj]
    have hf1 : L.form (σ β) α = L.form β (σ.symm α) := by
      have h2 := σ.map_app β (σ.symm α)
      rwa [σ.apply_symm_apply] at h2
    have hf2 : L.form α (((σ * τ * σ⁻¹) ^ (orderOf τ / 2)) α) =
        L.form (σ.symm α) ((τ ^ (orderOf τ / 2)) (σ.symm α)) := by
      rw [conj_pow, Isometry.mul_apply, Isometry.mul_apply, Isometry.inv_apply]
      have h2 := σ.map_app (σ.symm α) ((τ ^ (orderOf τ / 2)) (σ.symm α))
      rwa [σ.apply_symm_apply] at h2
    rw [hf1, hf2]
    exact h1
  · intro α hα hτα k hk
    have hα' : σ.symm α ∈ L.carrier := (σ.symm.apply_mem_carrier_iff α).mpr hα
    have hτα' : τ (σ.symm α) = σ.symm α := by
      rw [Isometry.mul_apply, Isometry.mul_apply, Isometry.inv_apply] at hτα
      exact σ.injective (by simpa [σ.apply_symm_apply] using hτα)
    have hk' : L.form (σ.symm α) (σ.symm α) = (2 * k : ℚ) := by
      rwa [σ.symm.map_app]
    obtain ⟨⟨x₀, hx₀0, hx₀w, hx₀wt⟩, hact⟩ := hfix (σ.symm α) hα' hτα' k hk'
    refine ⟨⟨x₀, hx₀0, (hws α).symm ▸ hx₀w, hx₀wt⟩, fun x hx hwt ↦ ?_⟩
    rw [hws] at hx
    have hf1 : L.form (σ β) α = L.form β (σ.symm α) := by
      have h2 := σ.map_app β (σ.symm α)
      rwa [σ.apply_symm_apply] at h2
    rw [hf1]
    exact hact x hx hwt

/-- Under standard Lean axioms, for any order `1 < ord`, the trivial self-identification
`(W := V₀, ζ := g, eqv := FormalVertexEquiv.refl _)` violates the Lagrangian transversality
condition of `IsLatticeCyclicOrbifold`. Thus a non-trivial orbifold cannot be vacuously
instantiated by the base lattice VOA with the same automorphism and identity fixed-point map. -/
theorem IsLatticeCyclicOrbifold.not_refl_transversal {V₀ : HolomorphicC24VOA}
    (g : HolomorphicC24VOA.Iso V₀ V₀) {ord : ℕ} (hord : 1 < ord) :
    ¬ (∀ r : ℕ, 0 < r → r < ord → ∀ k : ℕ,
      ¬ Nonempty (FormalVertexModuleEquiv
        ((autEigenspaceModule V₀.va g.toEquiv
            (Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / (ord : ℂ))))).comap
          (FormalVertexEquiv.refl (fixedVOA V₀.va g.toEquiv)).symm.toFormalVertexHom)
        (autEigenspaceModule V₀.va g.toEquiv
          (Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (ord : ℂ))))))) := by
  intro h
  refine h 1 Nat.zero_lt_one hord 1 ⟨?_⟩
  let W := autEigenspaceModule V₀.va g.toEquiv
    (Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) / (ord : ℂ))))
  refine ⟨LinearEquiv.refl ℂ _, fun a n u ↦ ?_⟩
  change (((W.comap
    (FormalVertexEquiv.refl (fixedVOA V₀.va g.toEquiv)).symm.toFormalVertexHom).field a)[[n]]) u =
    ((W.field a)[[n]]) u
  rw [FormalVertexModule.comap_field_apply]
  have ha : (FormalVertexEquiv.refl (fixedVOA V₀.va g.toEquiv)).symm.toFormalVertexHom a = a := by
    simp
  rw [ha]

/-- Under standard Lean axioms, if a single VOA automorphism `g` acts on a nonzero vector `x` by
both $\exp(2\pi i \langle \beta_1, \alpha \rangle)$ and
$\exp(2\pi i \langle \beta_2, \alpha \rangle)$, then $\langle \beta_1 - \beta_2, \alpha \rangle$
is an integer. Thus the standard-lift shift condition in `IsLatticeCyclicOrbifold` pins `β`
modulo the dual fixed-point lattice $(L^\tau)^*$. -/
theorem exists_int_form_sub_of_exp_smul_eq {W V : Type*} [AddCommGroup W] [Module ℚ W]
    [AddCommGroup V] [Module ℂ V] {L : IntegralLattice W} {β₁ β₂ α : W} {x y : V}
    (hx : x ≠ 0)
    (h₁ : y = Complex.exp (2 * Real.pi * Complex.I * (L.form β₁ α : ℂ)) • x)
    (h₂ : y = Complex.exp (2 * Real.pi * Complex.I * (L.form β₂ α : ℂ)) • x) :
    ∃ z : ℤ, (z : ℚ) = L.form (β₁ - β₂) α := by
  have hsc : Complex.exp (2 * Real.pi * Complex.I * (L.form β₁ α : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (L.form β₂ α : ℂ)) :=
    smul_left_injective ℂ hx (h₁.symm.trans h₂)
  have hdiff : Complex.exp (2 * Real.pi * Complex.I * (L.form (β₁ - β₂) α : ℂ)) = 1 := by
    rw [map_sub, LinearMap.sub_apply, Rat.cast_sub, mul_sub, Complex.exp_sub, hsc,
      div_self (Complex.exp_ne_zero _)]
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp hdiff
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcast : (L.form (β₁ - β₂) α : ℂ) = (z : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc (2 * Real.pi * Complex.I : ℂ) * (L.form (β₁ - β₂) α : ℂ)
        = (z : ℂ) * (2 * Real.pi * Complex.I) := hz
      _ = (2 * Real.pi * Complex.I) * (z : ℂ) := mul_comm _ _
  refine ⟨z, Rat.cast_injective (α := ℂ) ?_⟩
  simpa using hcast.symm

/-! ### 4. Tightness and non-degeneracy checks -/

section TightnessChecks

example : Nonempty (LatticeIsometryLift (unitLattice (Fin 0))
    (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms zeroDerivationComplexGrading
    (1 : Isometry (unitLattice (Fin 0)) (unitLattice (Fin 0)))
    (FormalVertexEquiv.refl (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms)) :=
  ⟨{ toLinearMap := 0
     map_mem_wt_one := fun _ ↦ Submodule.zero_mem _
     ncoeff_zero_eq_zero := fun _ _ ↦ by simp
     ncoeff_one_eq_form := fun u _ ↦ by rw [Subsingleton.elim u 0]; simp
     mem_span_of_comm := fun x hx _ ↦ by
       rw [zeroDerivationComplexGrading_of_ne_zero one_ne_zero, Submodule.mem_bot] at hx
       subst hx; exact Submodule.zero_mem _
     weightSpace_ne_bot_of_mem := fun _ _ ↦
       ⟨1, one_ne_zero, fun u ↦ by rw [Subsingleton.elim u 0]; simp⟩
     exists_mem_of_weightVector := fun μ _ ↦
       ⟨0, Submodule.zero_mem _, fun u ↦ by rw [Subsingleton.elim u 0, map_zero]; simp⟩
     map_apply := fun _ ↦ by simp }⟩

example : ¬ Nonempty (LatticeCartanEmbedding (unitLattice (Fin 1))
    (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms zeroDerivationComplexGrading) := by
  rintro ⟨ι⟩
  have hmem := ι.map_mem_wt_one (fun _ ↦ 1)
  rw [zeroDerivationComplexGrading_of_ne_zero one_ne_zero, Submodule.mem_bot] at hmem
  have h0 : (fun _ : Fin 1 ↦ (1 : ℚ)) = 0 :=
    ι.injective (isPosDef_unitLattice (Fin 1)) (by simp [Derivation.formalVertexAxioms_vacuum])
      (hmem.trans (map_zero ι.toLinearMap).symm)
  exact one_ne_zero (congrFun h0 0)

example {L : IntegralLattice (Fin 24 → ℚ)} (hpos : L.IsPosDef) {V : HolomorphicC24VOA}
    (l₁ : LatticeIsometryLift L V.va V.wt (1 : Isometry L L)
      (1 : HolomorphicC24VOA.Iso V V).toEquiv)
    (l₂ : LatticeIsometryLift L V.va V.wt (Isometry.neg L)
      (1 : HolomorphicC24VOA.Iso V V).toEquiv)
    (hemb : l₁.toLatticeCartanEmbedding = l₂.toLatticeCartanEmbedding) : False := by
  have heq : (1 : Isometry L L) = Isometry.neg L :=
    l₁.isometry_unique l₂ hemb hpos (vacuum_ne_zero_of_holomorphicC24 V)
  have hv := congrArg (fun (f : Isometry L L) ↦ f (Pi.single 0 (1 : ℚ))) heq
  have h0 := congrFun hv 0
  simp at h0
  norm_num at h0

example : (1 : ℂ) ∈ autEigenspace (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms
    (FormalVertexEquiv.refl (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms) 1 := by
  rw [mem_autEigenspace_iff, FormalVertexEquiv.refl_apply, one_smul]

end TightnessChecks

end PaperLib.VertexOperatorAlgebra.HolomorphicC24
