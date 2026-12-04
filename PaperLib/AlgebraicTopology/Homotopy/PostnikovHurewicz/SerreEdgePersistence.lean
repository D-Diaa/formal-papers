/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import Mathlib.RingTheory.Noetherian.Basic
public import PaperLib.Algebra.Group.SouleSerreClass
public import TauCeti.Algebra.Homology.SpectralSequence.SerreClass
public import TauCeti.AlgebraicTopology.SerreClass.Torsion

/-!
# Serre-Class Edge Persistence and Eigenvalue Differential Annihilation

This module develops two structural persistence principles for first-quadrant homological
spectral sequences in an abelian category `C`:

1. **First-quadrant edge epimorphisms and Serre-class edge persistence**
   (`edgeStep`, `edgeToInfty`, `isoModSerre_edgeToInfty`, `isoModSerre_edgeComposite`):
   in a first-quadrant homological spectral sequence `E^r_{p, q}` (`d_r : E^r_{p, q} ⟶
   E^r_{p - r, q + r - 1}`), if every off-edge entry `E²_{p, q}` with `p + q ∈ {n, n + 1}` and
   `(p, q) ≠ (0, n)` lies in a Serre class `𝒞`, then the edge epimorphism
   `E²_{0, n} ↠ E^{n+2}_{0, n}` and the full edge morphism `E²_{0, n} ⟶ H_n` into any strongly
   convergent finite filtration abutment are `𝒞`-isomorphisms.
2. **Concrete Serre classes on modules**
   (`serreClassComap`, `moduleFiniteSerreClass`, `isTorsionModInt`,
   `isKilledBySomePowerModInt`, `souleSerreClassModInt`):
   finitely generated modules over any Noetherian commutative ring, torsion `ℤ`-modules,
   `d`-power-torsion `ℤ`-modules, and Soulé's bounded-torsion Serre classes.
3. **Eigenvalue / polynomial differential annihilation**
   (`weightAnnihilatorPoly`, `weightDifferentialFactor`,
   `weightDifferentialFactor_smul_d_eq_zero`,
   `weightDifferentialFactor_pow_smul_kernel_edgeToInfty_eq_zero`):
   if an endomorphism `ψ` of a first-quadrant homological spectral sequence acts as scalar `k` on
   `E²_{0, n}` and is annihilated by `∏_{w=2}^{n+1} (ψ - k^w)` on all other `E²_{p, q}` with
   `p + q ∈ {n, n + 1}`, then every differential `d_r` (`r ≥ 2`) hitting `E^r_{0, n}` is killed
   by `∏_{w=2}^{n+1} (k - k^w)`, and `(∏_{w=2}^{n+1} (k - k^w))^n` annihilates
   `ker(E²_{0, n} ↠ E^{n+2}_{0, n})`.
4. **Sharpness counterexample** (`not_weightDifferentialFactor_smul_d_eq_zero_of_matching_weight`):
   an explicit first-quadrant spectral sequence over `ℤ` with `d_2 = id_ℤ : E²_{2, 1} ⟶ E²_{0, 2}`
   and endomorphism `ψ = 2 · id` showing the polynomial annihilation hypothesis on off-edge
   bidegrees is sharp and non-vacuous.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 2 and Chapter 5.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294.
* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. 55 (1979), 251–295.
-/

public section

noncomputable section

open CategoryTheory Limits ZeroObject

universe u v

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

/-! ### Section 1: Homological spectral sequences and pagewise isomorphisms -/

section HomologicalSS

/-- A homological spectral sequence in an abelian category `C` starting at page `r₀`, with
differentials `d_r : E^r_{p, q} ⟶ E^r_{p - r, q + r - 1}`. -/
abbrev HomologicalSpectralSequence (C : Type u) [Category.{v} C] [Abelian C] (r₀ : ℤ) :=
  SpectralSequence C (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) r₀

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A morphism of spectral sequences that is an isomorphism at every bidegree on every page is an
isomorphism in `SpectralSequence`. -/
def spectralSequenceIsoOfPagewiseIsIso {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    {E E' : SpectralSequence C c r₀} (φ : E ⟶ E')
    (h : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : κ), IsIso ((φ.hom r hr).f pq)) : E ≅ E' :=
  have hPage : ∀ (r : ℤ) (hr : r₀ ≤ r), IsIso (φ.hom r hr) := fun r hr ↦ by
    have : ∀ pq, IsIso ((φ.hom r hr).f pq) := h r hr
    exact HomologicalComplex.Hom.isIso_of_components (φ.hom r hr)
  let invHom : E' ⟶ E :=
    { hom := fun r hr ↦
        have : IsIso (φ.hom r hr) := hPage r hr
        inv (φ.hom r hr)
      comm := fun r r' pq hrr' hr ↦ by
        have hr' : r₀ ≤ r' := by omega
        have := hPage r hr
        have := hPage r' hr'
        have hcomp : HomologicalComplex.homologyMap (inv (φ.hom r hr)) pq ≫
              HomologicalComplex.homologyMap (φ.hom r hr) pq = 𝟙 _ := by
          rw [← HomologicalComplex.homologyMap_comp, IsIso.inv_hom_id,
            HomologicalComplex.homologyMap_id]
        have hφ := φ.comm r r' pq hrr' hr
        have := h r' hr' pq
        have hinvf : (inv (φ.hom r' hr')).f pq = inv ((φ.hom r' hr').f pq) := by
          rw [← cancel_epi ((φ.hom r' hr').f pq), IsIso.hom_inv_id,
            ← HomologicalComplex.comp_f, IsIso.hom_inv_id]
          rfl
        rw [hinvf, IsIso.eq_comp_inv, Category.assoc, ← hφ, ← Category.assoc, hcomp,
          Category.id_comp] }
  { hom := φ
    inv := invHom
    hom_inv_id := by
      refine SpectralSequence.hom_ext fun r hr ↦ ?_
      have := hPage r hr
      exact IsIso.hom_inv_id (φ.hom r hr)
    inv_hom_id := by
      refine SpectralSequence.hom_ext fun r hr ↦ ?_
      have := hPage r hr
      exact IsIso.inv_hom_id (φ.hom r hr) }

@[simp]
theorem spectralSequenceIsoOfPagewiseIsIso_hom {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    {E E' : SpectralSequence C c r₀} (φ : E ⟶ E')
    (h : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : κ), IsIso ((φ.hom r hr).f pq)) :
    (spectralSequenceIsoOfPagewiseIsIso φ h).hom = φ :=
  (rfl)

/-- A homological spectral sequence starting at page `2` is **first-quadrant** if every entry
`E²_{p, q}` with `p < 0` or `q < 0` is zero. -/
abbrev IsFirstQuadrant (E : HomologicalSpectralSequence C 2) : Prop :=
  ∀ p q : ℤ, (p < 0 ∨ q < 0) → IsZero ((E.page 2 le_rfl).X (p, q))

/-- First-quadrant vanishing persists to every page `r ≥ 2`. -/
theorem isZero_page_X_of_isFirstQuadrant {E : HomologicalSpectralSequence C 2}
    (hE : IsFirstQuadrant E) {r : ℤ} (hr : 2 ≤ r) {p q : ℤ} (hpq : p < 0 ∨ q < 0) :
    IsZero ((E.page r hr).X (p, q)) := by
  induction r, hr using Int.leInduction with
  | base => exact hE p q hpq
  | succ r hr ih =>
    exact (ShortComplex.isZero_homology_of_isZero_X₂ _ ih).of_iso
      (E.iso r (r + 1) (p, q) rfl hr).symm

/-- At `(0, n)` on any page `r ≥ 2` of a first-quadrant homological spectral sequence, the
outgoing differential vanishes, so `iCycles` is an isomorphism. -/
theorem isIso_iCycles_edge {E : HomologicalSpectralSequence C 2} (hE : IsFirstQuadrant E)
    (n : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    IsIso ((E.page r hr).iCycles (0, (n : ℤ))) := by
  have hnext : (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).next (0, (n : ℤ)) =
      (-r, (n : ℤ) + r - 1) :=
    (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).next_eq' (by
      simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]
      omega)
  have hz : IsZero ((E.page r hr).X
      ((ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).next (0, (n : ℤ)))) := by
    rw [hnext]
    exact isZero_page_X_of_isFirstQuadrant hE hr (Or.inl (by omega))
  exact ((E.page r hr).sc (0, (n : ℤ))).isIso_iCycles (hz.eq_of_tgt _ _)

/-- The canonical one-page edge epimorphism `E^r_{0, n} ↠ E^{r+1}_{0, n}` in a first-quadrant
homological spectral sequence. -/
def edgeStep (E : HomologicalSpectralSequence C 2) (hE : IsFirstQuadrant E) (n : ℕ)
    (r : ℤ) (hr : 2 ≤ r) :
    (E.page r hr).X (0, (n : ℤ)) ⟶ (E.page (r + 1) (by omega)).X (0, (n : ℤ)) :=
  have : IsIso ((E.page r hr).iCycles (0, (n : ℤ))) := isIso_iCycles_edge hE n r hr
  inv ((E.page r hr).iCycles (0, (n : ℤ))) ≫
    (E.page r hr).homologyπ (0, (n : ℤ)) ≫
    (E.iso r (r + 1) (0, (n : ℤ)) rfl hr).hom

theorem edgeStep_eq (E : HomologicalSpectralSequence C 2) (hE : IsFirstQuadrant E) (n : ℕ)
    (r : ℤ) (hr : 2 ≤ r) :
    edgeStep E hE n r hr =
      (have : IsIso ((E.page r hr).iCycles (0, (n : ℤ))) := isIso_iCycles_edge hE n r hr
       inv ((E.page r hr).iCycles (0, (n : ℤ))) ≫
         (E.page r hr).homologyπ (0, (n : ℤ)) ≫
         (E.iso r (r + 1) (0, (n : ℤ)) rfl hr).hom) := by
  rfl

instance epi_edgeStep (E : HomologicalSpectralSequence C 2) (hE : IsFirstQuadrant E) (n : ℕ)
    (r : ℤ) (hr : 2 ≤ r) : Epi (edgeStep E hE n r hr) := by
  have := isIso_iCycles_edge hE n r hr
  dsimp only [edgeStep]
  infer_instance

theorem d_comp_edgeStep_eq_zero (E : HomologicalSpectralSequence C 2) (hE : IsFirstQuadrant E)
    (n : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    (E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)) ≫ edgeStep E hE n r hr = 0 := by
  have : IsIso ((E.page r hr).iCycles (0, (n : ℤ))) := isIso_iCycles_edge hE n r hr
  have : IsIso (((E.page r hr).sc (0, (n : ℤ))).iCycles) := this
  have hprev : (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).prev (0, (n : ℤ)) =
      (r, (n : ℤ) - r + 1) :=
    (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).prev_eq' (by
      simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]
      omega)
  have hto : ((E.page r hr).sc (0, (n : ℤ))).f ≫ inv (((E.page r hr).sc (0, (n : ℤ))).iCycles) =
      ((E.page r hr).sc (0, (n : ℤ))).toCycles := by
    rw [IsIso.comp_inv_eq]
    exact ((E.page r hr).sc (0, (n : ℤ))).toCycles_i.symm
  have hf : (E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)) ≫
      inv ((E.page r hr).iCycles (0, (n : ℤ))) ≫ (E.page r hr).homologyπ (0, (n : ℤ)) = 0 := by
    change (E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)) ≫
      inv (((E.page r hr).sc (0, (n : ℤ))).iCycles) ≫
      ((E.page r hr).sc (0, (n : ℤ))).homologyπ = 0
    have hd : (E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)) =
        eqToHom (congrArg ((E.page r hr).X) hprev.symm) ≫
          ((E.page r hr).sc (0, (n : ℤ))).f := by
      change (E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)) =
        eqToHom (congrArg ((E.page r hr).X) hprev.symm) ≫
          (E.page r hr).d ((ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).prev (0, (n : ℤ))) (0, (n : ℤ))
      generalize hP : (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).prev (0, (n : ℤ)) = P at hprev ⊢
      subst hprev
      simp
    rw [hd, Category.assoc, ← Category.assoc (((E.page r hr).sc (0, (n : ℤ))).f), hto,
      ShortComplex.toCycles_comp_homologyπ, comp_zero]
  dsimp only [edgeStep]
  rw [← Category.assoc, ← Category.assoc, Category.assoc ((E.page r hr).d _ _), hf, zero_comp]

/-- `edgeStep E hE n r hr` exhibits `E^{r+1}_{0, n}` as the cokernel of the incoming differential
`d_r : E^r_{r, n - r + 1} ⟶ E^r_{0, n}`. -/
def isColimitEdgeStep (E : HomologicalSpectralSequence C 2) (hE : IsFirstQuadrant E) (n : ℕ)
    (r : ℤ) (hr : 2 ≤ r) :
    IsColimit (CokernelCofork.ofπ (edgeStep E hE n r hr)
      (d_comp_edgeStep_eq_zero E hE n r hr)) := by
  have : IsIso ((E.page r hr).iCycles (0, (n : ℤ))) := isIso_iCycles_edge hE n r hr
  have : IsIso (((E.page r hr).sc (0, (n : ℤ))).iCycles) := this
  have hprev : (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).prev (0, (n : ℤ)) =
      (r, (n : ℤ) - r + 1) :=
    (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).prev_eq' (by
      simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]
      omega)
  let S := (E.page r hr).sc (0, (n : ℤ))
  have htoW : ∀ {W : C} (w : (E.page r hr).X (0, (n : ℤ)) ⟶ W),
      (E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)) ≫ w = 0 →
        S.toCycles ≫ (S.iCycles ≫ w) = 0 := fun w hw ↦ by
    rw [← Category.assoc, S.toCycles_i]
    have hd : S.f = eqToHom (congrArg ((E.page r hr).X) hprev) ≫
        (E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)) := by
      change (E.page r hr).d ((ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).prev (0, (n : ℤ)))
          (0, (n : ℤ)) = _
      generalize hP : (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).prev (0, (n : ℤ)) = P at hprev ⊢
      subst hprev
      simp
    rw [hd, Category.assoc, hw, comp_zero]
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun {W} w hw ↦ (E.iso r (r + 1) (0, (n : ℤ)) rfl hr).inv ≫
      S.homologyIsCokernel.desc (CokernelCofork.ofπ (S.iCycles ≫ w) (htoW w hw)))
    (fun {W} w hw ↦ ?_) (fun {W} w hw m hm ↦ ?_)
  · dsimp only [edgeStep]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
    have hfac : S.homologyπ ≫
        S.homologyIsCokernel.desc (CokernelCofork.ofπ (S.iCycles ≫ w) (htoW w hw)) =
        S.iCycles ≫ w :=
      S.homologyIsCokernel.fac (CokernelCofork.ofπ (S.iCycles ≫ w) (htoW w hw))
        WalkingParallelPair.one
    change inv S.iCycles ≫ S.homologyπ ≫ _ = w
    rw [hfac, IsIso.inv_hom_id_assoc]
  · rw [← cancel_epi (edgeStep E hE n r hr), hm]
    dsimp only [edgeStep]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
    have hfac : S.homologyπ ≫
        S.homologyIsCokernel.desc (CokernelCofork.ofπ (S.iCycles ≫ w) (htoW w hw)) =
        S.iCycles ≫ w :=
      S.homologyIsCokernel.fac (CokernelCofork.ofπ (S.iCycles ≫ w) (htoW w hw))
        WalkingParallelPair.one
    change w = inv S.iCycles ≫ S.homologyπ ≫ _
    rw [hfac, IsIso.inv_hom_id_assoc]

/-- Naturality of `edgeStep` under any morphism of first-quadrant homological spectral
sequences. -/
@[reassoc]
theorem edgeStep_naturality {E E' : HomologicalSpectralSequence C 2}
    (hE : IsFirstQuadrant E) (hE' : IsFirstQuadrant E') (φ : E ⟶ E') (n : ℕ)
    (r : ℤ) (hr : 2 ≤ r) :
    ((φ.hom r hr).f (0, (n : ℤ))) ≫ edgeStep E' hE' n r hr =
      edgeStep E hE n r hr ≫ ((φ.hom (r + 1) (by omega)).f (0, (n : ℤ))) := by
  have := isIso_iCycles_edge hE n r hr
  have := isIso_iCycles_edge hE' n r hr
  dsimp only [edgeStep]
  have hcyc : ((E.page r hr).iCycles (0, (n : ℤ))) ≫ ((φ.hom r hr).f (0, (n : ℤ))) =
      HomologicalComplex.cyclesMap (φ.hom r hr) (0, (n : ℤ)) ≫
        ((E'.page r hr).iCycles (0, (n : ℤ))) :=
    (HomologicalComplex.cyclesMap_i (φ.hom r hr) (0, (n : ℤ))).symm
  have hcyc' : ((φ.hom r hr).f (0, (n : ℤ))) ≫ inv ((E'.page r hr).iCycles (0, (n : ℤ))) =
      inv ((E.page r hr).iCycles (0, (n : ℤ))) ≫
        HomologicalComplex.cyclesMap (φ.hom r hr) (0, (n : ℤ)) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, hcyc]
  rw [← Category.assoc, hcyc', Category.assoc,
    ← HomologicalComplex.homologyπ_naturality_assoc (φ.hom r hr) (0, (n : ℤ)),
    φ.comm r (r + 1) (0, (n : ℤ)) rfl hr]
  simp only [Category.assoc]

/-- Iterated edge epimorphism `E²_{0, n} ↠ E^{2+m}_{0, n}`. -/
def edgeIter (E : HomologicalSpectralSequence C 2) (hE : IsFirstQuadrant E) (n : ℕ) :
    ∀ m : ℕ, (E.page 2 le_rfl).X (0, (n : ℤ)) ⟶ (E.page (2 + m) (by omega)).X (0, (n : ℤ))
  | 0 => 𝟙 _
  | m + 1 => edgeIter E hE n m ≫ edgeStep E hE n (2 + m) (by omega) ≫
      eqToHom (by congr 1)

@[simp]
theorem edgeIter_zero (E : HomologicalSpectralSequence C 2) (hE : IsFirstQuadrant E) (n : ℕ) :
    edgeIter E hE n 0 = 𝟙 _ := by
  rfl

theorem edgeIter_succ (E : HomologicalSpectralSequence C 2) (hE : IsFirstQuadrant E) (n m : ℕ) :
    edgeIter E hE n (m + 1) =
      edgeIter E hE n m ≫ edgeStep E hE n (2 + m) (by omega) ≫ eqToHom (by congr 1) := by
  rfl

instance epi_edgeIter (E : HomologicalSpectralSequence C 2) (hE : IsFirstQuadrant E) (n m : ℕ) :
    Epi (edgeIter E hE n m) := by
  induction m with
  | zero =>
    dsimp only [edgeIter]
    infer_instance
  | succ m ih =>
    dsimp only [edgeIter]
    infer_instance

/-- The canonical edge epimorphism `E²_{0, n} ↠ E^{2+n}_{0, n}` onto the stabilized `E^∞_{0, n}`
page in a first-quadrant homological spectral sequence. -/
abbrev edgeToInfty (E : HomologicalSpectralSequence C 2) (hE : IsFirstQuadrant E) (n : ℕ) :
    (E.page 2 le_rfl).X (0, (n : ℤ)) ⟶ (E.page (2 + n) (by omega)).X (0, (n : ℤ)) :=
  edgeIter E hE n n

theorem edgeIter_naturality {E E' : HomologicalSpectralSequence C 2}
    (hE : IsFirstQuadrant E) (hE' : IsFirstQuadrant E') (φ : E ⟶ E') (n m : ℕ) :
    ((φ.hom 2 le_rfl).f (0, (n : ℤ))) ≫ edgeIter E' hE' n m =
      edgeIter E hE n m ≫ ((φ.hom (2 + m) (by omega)).f (0, (n : ℤ))) := by
  induction m with
  | zero => simp [edgeIter]
  | succ m ih =>
    dsimp only [edgeIter]
    rw [← Category.assoc, ih, Category.assoc,
      edgeStep_naturality_assoc hE hE' φ n (2 + m) (by omega)]
    have heq : ∀ (r₁ r₂ : ℤ) (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂) (h : r₁ = r₂),
        ((φ.hom r₁ hr₁).f (0, (n : ℤ))) ≫ eqToHom (by
            subst h
            rfl) =
          eqToHom (by
            subst h
            rfl) ≫ ((φ.hom r₂ hr₂).f (0, (n : ℤ))) := by
      rintro r₁ r₂ hr₁ hr₂ rfl
      simp
    have h1 := heq (2 + (m : ℤ) + 1) (2 + ((m + 1 : ℕ) : ℤ)) (by omega) (by omega) (by omega)
    simp only [Category.assoc]
    rw [← h1]

end HomologicalSS

/-! ### Section 2: Serre-class edge persistence -/

section SerreClassEdge

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C) [P.IsSerreClass]

/-- If `E²_{r, n - r + 1} ∈ P`, then the edge step `E^r_{0, n} ↠ E^{r+1}_{0, n}` is a
`P`-isomorphism. -/
theorem isoModSerre_edgeStep {E : HomologicalSpectralSequence C 2} (hE : IsFirstQuadrant E)
    (n : ℕ) (r : ℤ) (hr : 2 ≤ r) (hP : P ((E.page 2 le_rfl).X (r, (n : ℤ) - r + 1))) :
    P.isoModSerre (edgeStep E hE n r hr) := by
  refine P.isoModSerre_of_epi _ ?_
  have hPr : P ((E.page r hr).X (r, (n : ℤ) - r + 1)) :=
    E.prop_page_X_of_le P le_rfl hP r hr
  have hsc : ShortComplex.Exact
      (ShortComplex.mk ((E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)))
        (edgeStep E hE n r hr) (d_comp_edgeStep_eq_zero E hE n r hr)) :=
    ShortComplex.exact_of_g_is_cokernel _ (isColimitEdgeStep E hE n r hr)
  have hlift : Epi (kernel.lift (edgeStep E hE n r hr)
      ((E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)))
      (d_comp_edgeStep_eq_zero E hE n r hr)) :=
    (ShortComplex.exact_iff_epi_kernel_lift _).1 hsc
  exact P.prop_of_epi (kernel.lift (edgeStep E hE n r hr)
    ((E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)))
    (d_comp_edgeStep_eq_zero E hE n r hr)) hPr

/-- **Serre-class edge persistence to `E^{2+n}_{0, n}`.** If every entry `E²_{p, q}` with
`p + q = n + 1` and `p > 0`, `q ≥ 0` lies in the Serre class `P`, then the edge epimorphism
`edgeToInfty : E²_{0, n} ↠ E^{2+n}_{0, n}` is a `P`-isomorphism. -/
theorem isoModSerre_edgeToInfty {E : HomologicalSpectralSequence C 2} (hE : IsFirstQuadrant E)
    (n : ℕ)
    (hP : ∀ p q : ℤ, 0 ≤ p → 0 ≤ q → p + q = (n : ℤ) + 1 → p ≠ 0 →
      P ((E.page 2 le_rfl).X (p, q))) :
    P.isoModSerre (edgeToInfty E hE n) := by
  suffices ∀ m : ℕ, m ≤ n → P.isoModSerre (edgeIter E hE n m) from this n le_rfl
  intro m hm
  induction m with
  | zero =>
    dsimp only [edgeIter]
    exact P.isoModSerre_of_isIso _
  | succ m ih =>
    dsimp only [edgeIter]
    refine P.isoModSerre.comp_mem _ _ (ih (by omega))
      (P.isoModSerre.comp_mem _ _ ?_ (P.isoModSerre_of_isIso _))
    exact isoModSerre_edgeStep P hE n (2 + m) (by omega)
      (hP (2 + m) ((n : ℤ) - (2 + m) + 1) (by omega) (by omega) (by omega) (by omega))

/-- **Serre-class persistence across a finite filtration.** If `F_0 ⟶ F_1 ⟶ ⋯ ⟶ F_n ≅ H` is a
finite ascending filtration with monomorphic inclusions `ι_q : F_q ⟶ H` and every graded quotient
`cokernel (m_p : F_p ⟶ F_{p+1})` for `0 ≤ p < n` lies in the Serre class `P`, then
`ι_0 : F_0 ⟶ H` is a `P`-isomorphism. -/
theorem isoModSerre_filtration_zero_of_cokernels {H : C} (F : ℤ → C)
    (ι : ∀ q : ℤ, F q ⟶ H) [∀ q, Mono (ι q)]
    (m : ∀ q : ℤ, F q ⟶ F (q + 1)) (hm : ∀ q : ℤ, m q ≫ ι (q + 1) = ι q)
    (n : ℕ) [IsIso (ι n)]
    (hP : ∀ p : ℕ, p < n → P (cokernel (m p))) :
    P.isoModSerre (ι 0) := by
  have hMono : ∀ p : ℕ, Mono (m p) := fun p ↦
    mono_of_mono_fac (hm p)
  suffices ∀ k : ℕ, k ≤ n → P.isoModSerre (ι ((n - k : ℕ) : ℤ)) by
    have h0 := this n le_rfl
    rw [Nat.sub_self, Nat.cast_zero] at h0
    exact h0
  intro k hk
  induction k with
  | zero =>
    simpa using P.isoModSerre_of_isIso (ι n)
  | succ k ih =>
    have hstep : (n - (k + 1) : ℕ) < n := by omega
    have heq : (((n - (k + 1) : ℕ) : ℤ) + 1) = ((n - k : ℕ) : ℤ) := by omega
    have hfac : m (n - (k + 1) : ℕ) ≫ eqToHom (congrArg F heq) ≫ ι (n - k : ℕ) =
        ι (n - (k + 1) : ℕ) := by
      have h1 : eqToHom (congrArg F heq) ≫ ι (n - k : ℕ) = ι (((n - (k + 1) : ℕ) : ℤ) + 1) := by
        generalize hA : (((n - (k + 1) : ℕ) : ℤ) + 1) = A at heq ⊢
        subst heq
        simp
      rw [h1, hm]
    rw [← hfac]
    have := hMono (n - (k + 1) : ℕ)
    exact P.isoModSerre.comp_mem _ _
      (P.isoModSerre_of_mono _ (hP (n - (k + 1) : ℕ) hstep))
      (P.isoModSerre.comp_mem _ _ (P.isoModSerre_of_isIso _) (ih (by omega)))

/-- **Abstract Serre-class edge persistence theorem.** For a first-quadrant homological spectral
sequence `E` converging to a finitely filtered abutment `H` (with `F_0 H ≅ E^{2+n}_{0, n}`,
`F_p H / F_{p-1} H ≅ E^{2+n}_{p, n - p}` for `1 ≤ p ≤ n`, and `F_n H ≅ H`), if every off-edge
entry `E²_{p, q}` with `p + q ∈ {n, n + 1}` and `(p, q) ≠ (0, n)` lies in the Serre class `P`,
then the full edge morphism `E²_{0, n} ↠ E^{2+n}_{0, n} ≅ F_0 H ⟶ H` is a `P`-isomorphism. -/
theorem isoModSerre_edgeComposite {E : HomologicalSpectralSequence C 2} (hE : IsFirstQuadrant E)
    {H : C} (F : ℤ → C) (ι : ∀ q : ℤ, F q ⟶ H) [∀ q, Mono (ι q)]
    (m : ∀ q : ℤ, F q ⟶ F (q + 1)) (hm : ∀ q : ℤ, m q ≫ ι (q + 1) = ι q)
    (n : ℕ) [IsIso (ι n)]
    (e₀ : (E.page (2 + n) (by omega)).X (0, (n : ℤ)) ≅ F 0)
    (eGraded : ∀ p : ℕ, p < n →
      ((E.page (2 + n) (by omega)).X ((p : ℤ) + 1, (n : ℤ) - ((p : ℤ) + 1)) ≅ cokernel (m p)))
    (hP : ∀ p q : ℤ, 0 ≤ p → 0 ≤ q → (p + q = n ∨ p + q = (n : ℤ) + 1) →
      (p, q) ≠ (0, (n : ℤ)) → P ((E.page 2 le_rfl).X (p, q))) :
    P.isoModSerre (edgeToInfty E hE n ≫ e₀.hom ≫ ι 0) := by
  refine P.isoModSerre.comp_mem _ _
    (isoModSerre_edgeToInfty P hE n fun p q hp hq hpq hp0 ↦
      hP p q hp hq (Or.inr hpq) (fun h ↦ hp0 (congrArg Prod.fst h)))
    (P.isoModSerre.comp_mem _ _ (P.isoModSerre_of_isIso e₀.hom) ?_)
  refine isoModSerre_filtration_zero_of_cokernels P F ι m hm n fun p hp ↦ ?_
  have h2 : P ((E.page 2 le_rfl).X ((p : ℤ) + 1, (n : ℤ) - ((p : ℤ) + 1))) :=
    hP ((p : ℤ) + 1) ((n : ℤ) - ((p : ℤ) + 1)) (by omega) (by omega) (Or.inl (by omega))
      (fun h ↦ by
        have := congrArg Prod.fst h
        omega)
  exact P.prop_of_iso (eGraded p hp) (E.prop_page_X_of_le P le_rfl h2 (2 + n) (by omega))

/-! ### Section 3: Concrete Serre classes on modules -/

/-- Pullback of a Serre class along a functor between categories. -/
def serreClassComap {D : Type*} [Category* D] (F : C ⥤ D)
    (Q : ObjectProperty D) : ObjectProperty C :=
  fun X ↦ Q (F.obj X)

instance instIsSerreClassSerreClassComap {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (Q : ObjectProperty D) [Q.IsSerreClass] :
    (serreClassComap F Q).IsSerreClass where
  exists_zero := ⟨0, isZero_zero C, Q.prop_of_isZero (F.map_isZero (isZero_zero C))⟩
  prop_of_mono {X Y} f hf hY := Q.prop_of_mono (F.map f) hY
  prop_of_epi {X Y} f hf hX := Q.prop_of_epi (F.map f) hX
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have := hS.mono_f
    have := hS.epi_g
    exact Q.prop_X₂_of_shortExact (hS.map F) h₁ h₃

/-- The Serre class of finitely generated `R`-modules over a Noetherian commutative ring `R`
(in particular `AddGroup.FG` when `R = ℤ`). -/
def moduleFiniteSerreClass (R : Type u) [CommRing R] : ObjectProperty (ModuleCat.{u} R) :=
  fun M ↦ Module.Finite R M

/-- Characterization of membership in `moduleFiniteSerreClass`. -/
theorem prop_moduleFiniteSerreClass_iff (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :
    moduleFiniteSerreClass R M ↔ Module.Finite R M :=
  Iff.rfl

instance instIsSerreClassModuleFinite (R : Type u) [CommRing R] [IsNoetherianRing R] :
    (moduleFiniteSerreClass R).IsSerreClass where
  exists_zero :=
    ⟨ModuleCat.of R PUnit,
      ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by
          ext x
          change f.hom 0 = 0
          exact map_zero f.hom⟩⟩,
       fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by ext x⟩⟩⟩,
      show Module.Finite R PUnit from inferInstance⟩
  prop_of_mono {M N} f hf hN := by
    have : Module.Finite R N := hN
    have : IsNoetherian R N := isNoetherian_of_isNoetherianRing_of_finite R N
    have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).1 hf
    exact Module.Finite.of_injective f.hom hinj
  prop_of_epi {M N} f hf hM := by
    have : Module.Finite R M := hM
    have hsurj : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).1 hf
    exact Module.Finite.of_surjective f.hom hsurj
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have : Module.Finite R S.X₁ := h₁
    have : Module.Finite R S.X₃ := h₃
    have hex : Function.Exact S.f.hom S.g.hom :=
      LinearMap.exact_iff.2 hS.exact.moduleCat_range_eq_ker.symm
    have hsurj : Function.Surjective S.g.hom :=
      (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g
    exact Module.Finite.of_exact hex hsurj

/-- The Serre class of torsion `ℤ`-modules. -/
def isTorsionModInt : ObjectProperty (ModuleCat.{u} ℤ) :=
  serreClassComap (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}) AddCommGrpCat.isTorsion

/-- Characterization of membership in `isTorsionModInt` as additive torsion. -/
theorem prop_isTorsionModInt_iff (M : ModuleCat.{u} ℤ) :
    isTorsionModInt M ↔ IsAddTorsion M :=
  AddCommGrpCat.prop_isTorsion_iff ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).obj M)

instance instIsSerreClassIsTorsionModInt : isTorsionModInt.{u}.IsSerreClass :=
  inferInstanceAs (serreClassComap _ _).IsSerreClass

/-- The Serre class of `ℤ`-modules annihilated by some power of `d`. -/
def isKilledBySomePowerModInt (d : ℕ) : ObjectProperty (ModuleCat.{u} ℤ) :=
  serreClassComap (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u})
    (AddCommGrpCat.isKilledBySomePower d)

instance instIsSerreClassIsKilledBySomePowerModInt (d : ℕ) :
    (isKilledBySomePowerModInt.{u} d).IsSerreClass :=
  inferInstanceAs (serreClassComap _ _).IsSerreClass

/-- Soulé's bounded-torsion Serre class `𝒮_m` on `ModuleCat ℤ`. -/
def souleSerreClassModInt (m : ℕ) : ObjectProperty (ModuleCat.{u} ℤ) :=
  serreClassComap (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u})
    (AddCommGrpCat.souleSerreClass m)

instance instIsSerreClassSouleSerreClassModInt (m : ℕ) :
    (souleSerreClassModInt.{u} m).IsSerreClass :=
  inferInstanceAs (serreClassComap _ _).IsSerreClass

end SerreClassEdge

/-! ### Section 4: Eigenvalue / polynomial differential annihilation -/

section PolynomialAnnihilation

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Evaluate an integer polynomial `P : ℤ[X]` at an endomorphism `f : X ⟶ X` in a preadditive
category. -/
def evalIntPoly {X : C} (P : Polynomial ℤ) (f : X ⟶ X) : X ⟶ X :=
  (Polynomial.eval₂ (Int.castRingHom (End X)) (End.of f) P).asHom

theorem evalIntPoly_C {X : C} (c : ℤ) (f : X ⟶ X) :
    evalIntPoly (Polynomial.C c) f = c • 𝟙 X := by
  dsimp only [evalIntPoly]
  rw [Polynomial.eval₂_C]
  have hc : Int.castRingHom (End X) c = c • (1 : End X) := (zsmul_one c).symm
  rw [hc]
  rfl

theorem evalIntPoly_X {X : C} (f : X ⟶ X) :
    evalIntPoly Polynomial.X f = f := by
  dsimp only [evalIntPoly]
  rw [Polynomial.eval₂_X]

theorem evalIntPoly_zero {X : C} (f : X ⟶ X) :
    evalIntPoly 0 f = 0 := by
  dsimp only [evalIntPoly]
  rw [Polynomial.eval₂_zero]
  rfl

theorem evalIntPoly_one {X : C} (f : X ⟶ X) :
    evalIntPoly 1 f = 𝟙 X := by
  dsimp only [evalIntPoly]
  rw [Polynomial.eval₂_one, End.one_asHom]

theorem evalIntPoly_add {X : C} (P Q : Polynomial ℤ) (f : X ⟶ X) :
    evalIntPoly (P + Q) f = evalIntPoly P f + evalIntPoly Q f := by
  dsimp only [evalIntPoly]
  rw [Polynomial.eval₂_add]
  rfl

theorem evalIntPoly_mul {X : C} (P Q : Polynomial ℤ) (f : X ⟶ X) :
    evalIntPoly (P * Q) f = evalIntPoly Q f ≫ evalIntPoly P f := by
  dsimp only [evalIntPoly]
  have hcomm : ∀ k : ℤ, Commute (Int.castRingHom (End X) k) (End.of f) := fun k ↦ by
    have hk : Int.castRingHom (End X) k = k • (1 : End X) := (zsmul_one k).symm
    rw [Commute, SemiconjBy, hk, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [Polynomial.eval₂_mul_noncomm _ _ fun k ↦ hcomm (Q.coeff k), End.mul_asHom]

omit [Abelian C] in
private theorem end_pow_naturality {X Y : C} {f : X ⟶ X} {f' : Y ⟶ Y} {g : X ⟶ Y}
    (h : f ≫ g = g ≫ f') (m : ℕ) :
    ((End.of f) ^ m).asHom ≫ g = g ≫ ((End.of f') ^ m).asHom := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, End.one_asHom, End.one_asHom, Category.id_comp, Category.comp_id]
  | succ m ihm =>
    rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom]
    change (f ≫ ((End.of f) ^ m).asHom) ≫ g = g ≫ (f' ≫ ((End.of f') ^ m).asHom)
    rw [Category.assoc, ihm, ← Category.assoc, h, Category.assoc]

private theorem evalIntPoly_monomial {Z : C} (n : ℕ) (c : ℤ) (u : Z ⟶ Z) :
    evalIntPoly (Polynomial.monomial n c) u = c • ((End.of u) ^ n).asHom := by
  dsimp only [evalIntPoly]
  rw [Polynomial.eval₂_monomial, End.mul_asHom]
  have hc : Int.castRingHom (End Z) c = c • (1 : End Z) := (zsmul_one c).symm
  rw [hc]
  change ((End.of u) ^ n).asHom ≫ (c • 𝟙 Z) = c • ((End.of u) ^ n).asHom
  simp

theorem evalIntPoly_naturality {X Y : C} (P : Polynomial ℤ) {f : X ⟶ X} {f' : Y ⟶ Y} {g : X ⟶ Y}
    (h : f ≫ g = g ≫ f') :
    evalIntPoly P f ≫ g = g ≫ evalIntPoly P f' := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [evalIntPoly_add, evalIntPoly_add, Preadditive.add_comp, Preadditive.comp_add, hP, hQ]
  | monomial n c =>
    rw [evalIntPoly_monomial, evalIntPoly_monomial, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      end_pow_naturality h n]

theorem evalIntPoly_zsmul_id {X : C} (P : Polynomial ℤ) (k : ℤ) :
    evalIntPoly P (k • 𝟙 X) = (P.eval k) • 𝟙 X := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [evalIntPoly_add, Polynomial.eval_add, add_zsmul, hP, hQ]
  | monomial n c =>
    rw [Polynomial.eval_monomial, evalIntPoly_monomial]
    have hpow : ∀ m : ℕ, ((End.of (k • 𝟙 X)) ^ m).asHom = (k ^ m) • 𝟙 X := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero, End.one_asHom, pow_zero, one_zsmul]
      | succ m ihm =>
        rw [pow_succ, End.mul_asHom]
        change (k • 𝟙 X) ≫ ((End.of (k • 𝟙 X)) ^ m).asHom = (k ^ (m + 1)) • 𝟙 X
        rw [ihm, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, ← mul_smul,
          pow_succ']
    rw [hpow n, ← mul_smul]

/-- Polynomial annihilation passes from the middle object of a short complex to its homology. -/
theorem evalIntPoly_homologyMap_eq_zero {S : ShortComplex C} (φ : S ⟶ S) (P : Polynomial ℤ)
    (h : evalIntPoly P φ.τ₂ = 0) :
    evalIntPoly P (ShortComplex.homologyMap φ) = 0 := by
  have hcyc : evalIntPoly P (ShortComplex.cyclesMap φ) = 0 := by
    rw [← cancel_mono S.iCycles, zero_comp,
      evalIntPoly_naturality P (ShortComplex.cyclesMap_i φ), h, comp_zero]
  rw [← cancel_epi S.homologyπ, comp_zero,
    ← evalIntPoly_naturality P (ShortComplex.homologyπ_naturality φ).symm, hcyc, zero_comp]

/-- Polynomial annihilation of a spectral sequence endomorphism persists to every later page. -/
theorem evalIntPoly_page_f_eq_zero_of_le {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    {E : SpectralSequence C c r₀} (ψ : E ⟶ E) (P : Polynomial ℤ)
    {r : ℤ} (hr : r₀ ≤ r) {pq : κ}
    (h : evalIntPoly P ((ψ.hom r hr).f pq) = 0) (r' : ℤ) (hrr' : r ≤ r') :
    evalIntPoly P ((ψ.hom r' (hr.trans hrr')).f pq) = 0 := by
  induction r', hrr' using Int.leInduction with
  | base => exact h
  | succ r' hrr' ih =>
    have hH : evalIntPoly P (HomologicalComplex.homologyMap (ψ.hom r' (hr.trans hrr')) pq) = 0 :=
      evalIntPoly_homologyMap_eq_zero ((HomologicalComplex.shortComplexFunctor C _ pq).map
        (ψ.hom r' (hr.trans hrr'))) P ih
    have hcomm := ψ.comm r' (r' + 1) pq rfl (hr.trans hrr')
    rw [← cancel_epi (E.iso r' (r' + 1) pq rfl (hr.trans hrr')).hom, comp_zero,
      ← evalIntPoly_naturality P hcomm, hH, zero_comp]

/-- The weight annihilator polynomial `∏_{w=2}^{n+1} (X - k^w) ∈ ℤ[X]`. -/
def weightAnnihilatorPoly (n : ℕ) (k : ℤ) : Polynomial ℤ :=
  ∏ w ∈ Finset.Icc 2 (n + 1), (Polynomial.X - Polynomial.C (k ^ w))

/-- The scalar differential annihilation factor `∏_{w=2}^{n+1} (k - k^w) ∈ ℤ`. -/
def weightDifferentialFactor (n : ℕ) (k : ℤ) : ℤ :=
  ∏ w ∈ Finset.Icc 2 (n + 1), (k - k ^ w)

@[simp]
theorem eval_weightAnnihilatorPoly (n : ℕ) (k : ℤ) :
    (weightAnnihilatorPoly n k).eval k = weightDifferentialFactor n k := by
  simp [weightAnnihilatorPoly, weightDifferentialFactor, Polynomial.eval_prod]

/-- **Eigenvalue / polynomial differential annihilation.**
If an endomorphism `ψ` of a first-quadrant homological spectral sequence `E` acts as scalar `k`
on `E²_{0, n}` and is annihilated by `∏_{w=2}^{n+1} (ψ - k^w)` on all other `E²_{p, q}` with
`p + q ∈ {n, n + 1}`, then every differential `d_r : E^r_{r, n - r + 1} ⟶ E^r_{0, n}` (`r ≥ 2`)
hitting `E^r_{0, n}` is annihilated by `∏_{w=2}^{n+1} (k - k^w)`. -/
theorem weightDifferentialFactor_smul_d_eq_zero {E : HomologicalSpectralSequence C 2}
    (hE : IsFirstQuadrant E) (ψ : E ⟶ E) (n : ℕ) (k : ℤ)
    (hEdge : ((ψ.hom 2 le_rfl).f (0, (n : ℤ))) = k • 𝟙 _)
    (hOff : ∀ p q : ℤ, 0 ≤ p → 0 ≤ q → (p + q = n ∨ p + q = (n : ℤ) + 1) →
      (p, q) ≠ (0, (n : ℤ)) →
      evalIntPoly (weightAnnihilatorPoly n k) ((ψ.hom 2 le_rfl).f (p, q)) = 0)
    (r : ℤ) (hr : 2 ≤ r) :
    weightDifferentialFactor n k •
      ((E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ))) = 0 := by
  by_cases hq : 0 ≤ (n : ℤ) - r + 1
  · have hEdge_r : ((ψ.hom r hr).f (0, (n : ℤ))) = k • 𝟙 _ := by
      have h0 : evalIntPoly (Polynomial.X - Polynomial.C k)
          ((ψ.hom 2 le_rfl).f (0, (n : ℤ))) = 0 := by
        rw [hEdge, evalIntPoly_zsmul_id]
        simp
      have hr0 := evalIntPoly_page_f_eq_zero_of_le ψ (Polynomial.X - Polynomial.C k)
        le_rfl h0 r hr
      have hsub : Polynomial.X - Polynomial.C k = Polynomial.X + Polynomial.C (-k) := by
        rw [sub_eq_add_neg, Polynomial.C_neg]
      rw [hsub, evalIntPoly_add, evalIntPoly_X, evalIntPoly_C, neg_zsmul, add_neg_eq_zero] at hr0
      exact hr0
    have hSrc_r : evalIntPoly (weightAnnihilatorPoly n k)
        ((ψ.hom r hr).f (r, (n : ℤ) - r + 1)) = 0 :=
      evalIntPoly_page_f_eq_zero_of_le ψ (weightAnnihilatorPoly n k) le_rfl
        (hOff r ((n : ℤ) - r + 1) (by omega) hq (Or.inr (by omega))
          (fun h ↦ by
            have := congrArg Prod.fst h
            omega)) r hr
    have hcomm := (ψ.hom r hr).comm (r, (n : ℤ) - r + 1) (0, (n : ℤ))
    have hnat := evalIntPoly_naturality (weightAnnihilatorPoly n k) hcomm
    rw [hSrc_r, zero_comp, hEdge_r, evalIntPoly_zsmul_id, eval_weightAnnihilatorPoly,
      Preadditive.comp_zsmul, Category.comp_id] at hnat
    exact hnat.symm
  · have hz : IsZero ((E.page r hr).X (r, (n : ℤ) - r + 1)) :=
      isZero_page_X_of_isFirstQuadrant hE hr (Or.inr (by omega))
    rw [hz.eq_of_src ((E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ))) 0, zsmul_zero]

/-- **Iterated kernel annihilation for the edge epimorphism.** Under the hypotheses of
`weightDifferentialFactor_smul_d_eq_zero`, `(∏_{w=2}^{n+1} (k - k^w))^n` annihilates the kernel
of `edgeToInfty : E²_{0, n} ↠ E^{2+n}_{0, n}`. -/
theorem weightDifferentialFactor_pow_smul_kernel_edgeToInfty_eq_zero
    {E : HomologicalSpectralSequence C 2} (hE : IsFirstQuadrant E) (ψ : E ⟶ E) (n : ℕ) (k : ℤ)
    (hEdge : ((ψ.hom 2 le_rfl).f (0, (n : ℤ))) = k • 𝟙 _)
    (hOff : ∀ p q : ℤ, 0 ≤ p → 0 ≤ q → (p + q = n ∨ p + q = (n : ℤ) + 1) →
      (p, q) ≠ (0, (n : ℤ)) →
      evalIntPoly (weightAnnihilatorPoly n k) ((ψ.hom 2 le_rfl).f (p, q)) = 0) :
    (weightDifferentialFactor n k ^ n) • kernel.ι (edgeToInfty E hE n) = 0 := by
  let c := weightDifferentialFactor n k
  have hStep : ∀ (r : ℤ) (hr : 2 ≤ r), c • kernel.ι (edgeStep E hE n r hr) = 0 := by
    intro r hr
    have hsc : ShortComplex.Exact
        (ShortComplex.mk ((E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)))
          (edgeStep E hE n r hr) (d_comp_edgeStep_eq_zero E hE n r hr)) :=
      ShortComplex.exact_of_g_is_cokernel _ (isColimitEdgeStep E hE n r hr)
    have hlift : Epi (kernel.lift (edgeStep E hE n r hr)
        ((E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)))
        (d_comp_edgeStep_eq_zero E hE n r hr)) :=
      (ShortComplex.exact_iff_epi_kernel_lift _).1 hsc
    rw [← cancel_epi (kernel.lift (edgeStep E hE n r hr)
        ((E.page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)))
        (d_comp_edgeStep_eq_zero E hE n r hr)),
      Preadditive.comp_zsmul, kernel.lift_ι, comp_zero]
    exact weightDifferentialFactor_smul_d_eq_zero hE ψ n k hEdge hOff r hr
  suffices ∀ m : ℕ, (c ^ m) • kernel.ι (edgeIter E hE n m) = 0 from this n
  intro m
  induction m with
  | zero =>
    have hzero : kernel.ι (edgeIter E hE n 0) = 0 :=
      (isZero_kernel_of_mono (𝟙 _)).eq_of_src _ _
    rw [hzero, zsmul_zero]
  | succ m ih =>
    have hpage : E.page (2 + (m : ℤ) + 1) (by omega) =
        E.page (2 + ((m + 1 : ℕ) : ℤ)) (by omega) := by
      congr 1
    let eqH : (E.page (2 + (m : ℤ) + 1) (by omega)).X (0, (n : ℤ)) ⟶
        (E.page (2 + ((m + 1 : ℕ) : ℤ)) (by omega)).X (0, (n : ℤ)) :=
      eqToHom (congrArg (fun K ↦ K.X (0, (n : ℤ))) hpage)
    let g := edgeStep E hE n (2 + m) (by omega) ≫ eqH
    have heq : edgeIter E hE n (m + 1) = edgeIter E hE n m ≫ g := rfl
    have hkerG : c • (kernel.ι (edgeIter E hE n m ≫ g) ≫ edgeIter E hE n m) = 0 := by
      let u := kernel.lift (edgeStep E hE n (2 + m) (by omega))
        (kernel.ι (edgeIter E hE n m ≫ g) ≫ edgeIter E hE n m) (by
          rw [← cancel_mono eqH, Category.assoc, Category.assoc, zero_comp]
          exact kernel.condition (edgeIter E hE n m ≫ g))
      have hu : u ≫ kernel.ι (edgeStep E hE n (2 + m) (by omega)) =
          kernel.ι (edgeIter E hE n m ≫ g) ≫ edgeIter E hE n m := kernel.lift_ι _ _ _
      rw [← hu, ← Preadditive.comp_zsmul, hStep (2 + m) (by omega), comp_zero]
    have hfac : (c • kernel.ι (edgeIter E hE n m ≫ g)) ≫ edgeIter E hE n m = 0 := by
      rwa [Preadditive.zsmul_comp]
    let v := kernel.lift (edgeIter E hE n m) (c • kernel.ι (edgeIter E hE n m ≫ g)) hfac
    have hv : v ≫ kernel.ι (edgeIter E hE n m) = c • kernel.ι (edgeIter E hE n m ≫ g) :=
      kernel.lift_ι _ _ _
    have hstep : (c ^ (m + 1)) • kernel.ι (edgeIter E hE n m ≫ g) = 0 := by
      rw [pow_succ, mul_smul, ← hv, ← Preadditive.comp_zsmul, ih, comp_zero]
    rw [← kernelIsoOfEq_hom_comp_ι heq, ← Preadditive.comp_zsmul, hstep, comp_zero]

end PolynomialAnnihilation

/-! ### Section 5: Concrete ground computation and sharpness counterexample -/

section GroundAndCounterexample

/-- Explicit weight annihilation constant at `n = 2, k = 2`: `(2 - 2²)(2 - 2³) = 12`. -/
theorem weightDifferentialFactor_two_two : weightDifferentialFactor 2 2 = 12 := by
  have h : Finset.Icc (2 : ℕ) 3 = {2, 3} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [weightDifferentialFactor, show 2 + 1 = 3 from rfl, h]
  norm_num

/-- Concrete ground corollary at `n = 2, k = 2`: `12 • d_r = 0`. -/
theorem twelve_smul_d_eq_zero {C : Type u} [Category.{v} C] [Abelian C]
    {E : HomologicalSpectralSequence C 2} (hE : IsFirstQuadrant E) (ψ : E ⟶ E)
    (hEdge : ((ψ.hom 2 le_rfl).f (0, 2)) = (2 : ℤ) • 𝟙 _)
    (hOff : ∀ p q : ℤ, 0 ≤ p → 0 ≤ q → (p + q = 2 ∨ p + q = 3) → (p, q) ≠ (0, 2) →
      evalIntPoly (weightAnnihilatorPoly 2 2) ((ψ.hom 2 le_rfl).f (p, q)) = 0)
    (r : ℤ) (hr : 2 ≤ r) :
    (12 : ℤ) • ((E.page r hr).d (r, 2 - r + 1) (0, 2)) = 0 := by
  simpa [weightDifferentialFactor_two_two] using
    weightDifferentialFactor_smul_d_eq_zero hE ψ 2 2 hEdge hOff r hr

private def twoEntryX (pq : ℤ × ℤ) : ModuleCat.{0} ℤ :=
  if pq = (2, 1) ∨ pq = (0, 2) then ModuleCat.of ℤ ℤ else 0

private theorem twoEntryX_21 : twoEntryX (2, 1) = ModuleCat.of ℤ ℤ := rfl

private theorem twoEntryX_02 : twoEntryX (0, 2) = ModuleCat.of ℤ ℤ := rfl

private def twoEntryPageTwo :
    HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.up' (⟨-2, 1⟩ : ℤ × ℤ)) where
  X := twoEntryX
  d pq pq' :=
    if h : pq = (2, 1) ∧ pq' = (0, 2) then
      eqToHom (h.1 ▸ twoEntryX_21) ≫ 𝟙 (ModuleCat.of ℤ ℤ) ≫ eqToHom (h.2 ▸ twoEntryX_02.symm)
    else 0
  shape pq pq' h := by
    by_cases hpq : pq = (2, 1) ∧ pq' = (0, 2)
    · exfalso
      apply h
      simp [ComplexShape.up', hpq.1, hpq.2]
    · simp [hpq]
  d_comp_d' pq₁ pq₂ pq₃ _ _ := by
    by_cases h1 : pq₁ = (2, 1) ∧ pq₂ = (0, 2)
    · by_cases h2 : pq₂ = (2, 1) ∧ pq₃ = (0, 2)
      · have hne : ((0 : ℤ), (2 : ℤ)) ≠ (2, 1) := by
          intro h
          have h0 : (0 : ℤ) = 2 := congrArg Prod.fst h
          omega
        exact absurd (h1.2.symm.trans h2.1) hne
      · simp [h1]
    · simp [h1]

private theorem twoEntryPageTwo_X_eq :
    twoEntryPageTwo.X (2, 1) = twoEntryPageTwo.X (0, 2) :=
  twoEntryX_21.trans twoEntryX_02.symm

private theorem twoEntryPageTwo_d_21_02 :
    twoEntryPageTwo.d (2, 1) (0, 2) = eqToHom twoEntryPageTwo_X_eq := by
  dsimp only [twoEntryPageTwo]
  rw [dite_eq_left ⟨rfl, rfl⟩, Category.id_comp, eqToHom_trans]

private theorem isZero_twoEntryPageTwo_homology (pq : ℤ × ℤ) :
    IsZero (twoEntryPageTwo.homology pq) := by
  by_cases h1 : pq = (2, 1)
  · subst h1
    have hnext : (ComplexShape.up' (⟨-2, 1⟩ : ℤ × ℤ)).next (2, 1) = (0, 2) :=
      (ComplexShape.up' (⟨-2, 1⟩ : ℤ × ℤ)).next_eq' (by simp [ComplexShape.up'])
    have hmono : Mono ((twoEntryPageTwo.sc (2, 1)).g) := by
      change Mono (twoEntryPageTwo.d (2, 1) ((ComplexShape.up' (⟨-2, 1⟩ : ℤ × ℤ)).next (2, 1)))
      generalize hN : (ComplexShape.up' (⟨-2, 1⟩ : ℤ × ℤ)).next (2, 1) = N at hnext ⊢
      subst hnext
      rw [twoEntryPageTwo_d_21_02]
      infer_instance
    have hi0 : twoEntryPageTwo.iCycles (2, 1) = 0 := by
      rw [← cancel_mono (twoEntryPageTwo.sc (2, 1)).g, zero_comp]
      exact (twoEntryPageTwo.sc (2, 1)).iCycles_g
    have hcyc : IsZero (twoEntryPageTwo.cycles (2, 1)) :=
      IsZero.of_mono_eq_zero (twoEntryPageTwo.iCycles (2, 1)) hi0
    exact IsZero.of_epi (twoEntryPageTwo.homologyπ (2, 1)) hcyc
  · by_cases h2 : pq = (0, 2)
    · subst h2
      have hprev : (ComplexShape.up' (⟨-2, 1⟩ : ℤ × ℤ)).prev (0, 2) = (2, 1) :=
        (ComplexShape.up' (⟨-2, 1⟩ : ℤ × ℤ)).prev_eq' (by simp [ComplexShape.up'])
      have hepi : Epi ((twoEntryPageTwo.sc (0, 2)).f) := by
        change Epi (twoEntryPageTwo.d ((ComplexShape.up' (⟨-2, 1⟩ : ℤ × ℤ)).prev (0, 2)) (0, 2))
        generalize hP : (ComplexShape.up' (⟨-2, 1⟩ : ℤ × ℤ)).prev (0, 2) = P at hprev ⊢
        subst hprev
        rw [twoEntryPageTwo_d_21_02]
        infer_instance
      have hp0 : twoEntryPageTwo.pOpcycles (0, 2) = 0 := by
        rw [← cancel_epi (twoEntryPageTwo.sc (0, 2)).f, comp_zero]
        exact (twoEntryPageTwo.sc (0, 2)).f_pOpcycles
      have hop : IsZero (twoEntryPageTwo.opcycles (0, 2)) :=
        IsZero.of_epi_eq_zero (twoEntryPageTwo.pOpcycles (0, 2)) hp0
      exact IsZero.of_mono (twoEntryPageTwo.homologyι (0, 2)) hop
    · have hz : IsZero (twoEntryPageTwo.X pq) := by
        change IsZero (twoEntryX pq)
        dsimp only [twoEntryX]
        simp only [h1, h2, or_self, ↓reduceIte]
        exact isZero_zero _
      exact ShortComplex.isZero_homology_of_isZero_X₂ _ hz

/-- A concrete first-quadrant homological spectral sequence over `ℤ` whose `E²`-page consists of
`ℤ` at `(2, 1)` and `(0, 2)` linked by `d_2 = id_ℤ`, and `0` on all pages `r ≥ 3`. -/
def matchingWeightCounterexampleSS : HomologicalSpectralSequence (ModuleCat.{0} ℤ) 2 where
  page r _ :=
    if h : r = 2 then h ▸ twoEntryPageTwo else 0
  iso r r' pq hrr' hr := by
    by_cases hr2 : r = 2
    · subst hr2
      have hr'3 : r' ≠ 2 := by omega
      simp only [↓reduceDIte, hr'3]
      exact (isZero_twoEntryPageTwo_homology pq).iso
        ((HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.up' (⟨-r', r' - 1⟩ : ℤ × ℤ))
          pq).map_isZero (isZero_zero _))
    · have hr'ne : r' ≠ 2 := by omega
      simp only [hr2, hr'ne, ↓reduceDIte]
      have hz0 : IsZero ((0 : HomologicalComplex (ModuleCat.{0} ℤ)
          (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ))).X pq) :=
        (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ))
          pq).map_isZero (isZero_zero _)
      exact (ShortComplex.isZero_homology_of_isZero_X₂
        ((0 : HomologicalComplex (ModuleCat.{0} ℤ)
          (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ))).sc pq) hz0).iso
        ((HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.up' (⟨-r', r' - 1⟩ : ℤ × ℤ))
          pq).map_isZero (isZero_zero _))

theorem isFirstQuadrant_matchingWeightCounterexampleSS :
    IsFirstQuadrant matchingWeightCounterexampleSS := by
  intro p q hpq
  have hne1 : (p, q) ≠ (2, 1) := by
    intro h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    omega
  have hne2 : (p, q) ≠ (0, 2) := by
    intro h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    omega
  change IsZero (twoEntryX (p, q))
  dsimp only [twoEntryX]
  simp only [hne1, hne2, or_self, ↓reduceIte]
  exact isZero_zero _

/-- The scalar endomorphism `2 · id` on `matchingWeightCounterexampleSS`. -/
def matchingWeightEndo :
    matchingWeightCounterexampleSS ⟶ matchingWeightCounterexampleSS where
  hom r hr := (2 : ℤ) • 𝟙 (matchingWeightCounterexampleSS.page r hr)
  comm r r' pq hrr' hr := by
    have hr' : 2 ≤ r' := by omega
    have hmap : HomologicalComplex.homologyMap
        ((2 : ℤ) • 𝟙 (matchingWeightCounterexampleSS.page r hr)) pq = (2 : ℤ) • 𝟙 _ := by
      change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) _ pq).map ((2 : ℤ) • 𝟙 _) = _
      rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]
      rfl
    have hf : (((2 : ℤ) • 𝟙 (matchingWeightCounterexampleSS.page r' hr')).f pq) =
        (2 : ℤ) • 𝟙 _ := rfl
    rw [hmap, hf, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
      Category.comp_id]

/-- **Sharpness of the polynomial weight-annihilation hypothesis.** In
`matchingWeightCounterexampleSS`, the endomorphism `ψ = 2 · id` acts as `2` on `E²_{0, 2}` but
also acts with eigenvalue `2` (rather than weights `4, 8`) on `E²_{2, 1}`, and indeed
`12 • d_2 ≠ 0`. -/
theorem not_weightDifferentialFactor_smul_d_eq_zero_of_matching_weight :
    ((matchingWeightEndo.hom 2 le_rfl).f (0, 2) = (2 : ℤ) • 𝟙 _) ∧
      weightDifferentialFactor 2 2 •
        ((matchingWeightCounterexampleSS.page 2 le_rfl).d (2, 1) (0, 2)) ≠ 0 := by
  refine ⟨rfl, ?_⟩
  intro h
  rw [weightDifferentialFactor_two_two] at h
  change (12 : ℤ) • twoEntryPageTwo.d (2, 1) (0, 2) = 0 at h
  have hX1 : ModuleCat.of ℤ ℤ = twoEntryPageTwo.X (2, 1) := twoEntryX_21.symm
  have hX2 : ModuleCat.of ℤ ℤ = twoEntryPageTwo.X (0, 2) := twoEntryX_02.symm
  have hd : eqToHom hX1 ≫ twoEntryPageTwo.d (2, 1) (0, 2) = eqToHom hX2 := by
    change eqToHom twoEntryX_21.symm ≫
        (eqToHom twoEntryX_21 ≫ 𝟙 (ModuleCat.of ℤ ℤ) ≫ eqToHom twoEntryX_02.symm) =
      eqToHom twoEntryX_02.symm
    rw [Category.id_comp, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have h12 : eqToHom hX1 ≫ ((12 : ℤ) • twoEntryPageTwo.d (2, 1) (0, 2)) =
      (12 : ℤ) • eqToHom hX2 := by
    rw [Preadditive.comp_zsmul, hd]
  have hzero : ((12 : ℤ) • eqToHom hX2) = 0 := by
    rw [← h12, h, comp_zero]
  have hval : ((12 : ℤ) • eqToHom hX2).hom (1 : ℤ) = 0 := by
    rw [hzero]
    rfl
  have h12' : ((12 : ℤ) • eqToHom hX2).hom (1 : ℤ) = (eqToHom hX2).hom (12 : ℤ) := by
    rw [ModuleCat.hom_zsmul]
    change (12 : ℤ) • (eqToHom hX2).hom (1 : ℤ) = (eqToHom hX2).hom (12 : ℤ)
    rw [← map_zsmul]
    rfl
  rw [h12'] at hval
  have hinj := (ModuleCat.mono_iff_injective (eqToHom hX2)).1 inferInstance
  have h12_0 : (12 : ℤ) = 0 := hinj (hval.trans (map_zero _).symm)
  norm_num at h12_0

end GroundAndCounterexample

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
