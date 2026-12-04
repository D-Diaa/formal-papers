/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.MilnorTransfer
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Places of $F(X)$, Tame/Specialization Maps, and Degree Filtration

This module specializes `dvrTame` and `dvrSpec` to the finite and infinite places of the
rational function field $F(X)$ via `TauCeti.Place`, identifies the finite-place residue fields
with `AdjoinRoot p`, proves finiteness of tame residue support across all monic irreducible
polynomials $p \in F[X]$, and constructs the total finite tame residue map `ratFuncTameSum` and
Milnor's polynomial-degree filtration `ratFuncDegreeFiltration` under standard Lean axioms.

## Main definitions

* `PaperLib.MilnorK.adjoinRootEquivResidueField`, `PaperLib.MilnorK.ratFuncPolyUnit`: residue
  field identification and polynomial unit embedding for $F(X)$.
* `PaperLib.MilnorK.ratFuncTame`, `PaperLib.MilnorK.ratFuncSpec`,
  `PaperLib.MilnorK.ratFuncInftyTame`, `PaperLib.MilnorK.ratFuncInftySpec`: finite and infinite
  place tame residue and specialization maps.
* `PaperLib.MilnorK.ratFuncTameSum`, `PaperLib.MilnorK.ratFuncDegreeFiltration`: total finite
  tame residue homomorphism and Milnor's polynomial-degree filtration.

## Main results

* `PaperLib.MilnorK.ratFuncInftySpec_map_const`, `PaperLib.MilnorK.ratFuncMap_injective`:
  retraction at $\infty$ and injectivity of $K_n^{\mathrm{M}}(F) \to K_n^{\mathrm{M}}(F(X))$.
* `PaperLib.MilnorK.ratFuncTame_finite_support`: finite support of finite tame residues.
* `PaperLib.MilnorK.ratFuncDegreeFiltration_zero`,
  `PaperLib.MilnorK.iSup_ratFuncDegreeFiltration`: characterization of $L_0$ and exhaustion of
  $K_n^{\mathrm{M}}(F(X))$ by the degree filtration.

## References

* [J. Milnor, *Algebraic $K$-theory and quadratic forms*][milnor1970] (1970), Invent. Math. 9,
  318--344.
* [H. Bass and J. Tate, *The Milnor ring of a global field*][bass-tate1973] (1973), Lecture Notes
  in Math. 342, Springer, 349--446.
-/

public section

open scoped DirectSum Polynomial

namespace PaperLib.MilnorK

open _root_.MilnorKTheory

section RationalPlaces

section

variable {F : Type*} [Field F]

/-- Canonical $F$-algebra equivalence between `AdjoinRoot p` and the residue field of the finite
place `TauCeti.Place.adicOfIrreducible hp` of $F(X)$. -/
noncomputable def adjoinRootEquivResidueField {p : F[X]} (hp : Irreducible p) :
    AdjoinRoot p ≃ₐ[F] (TauCeti.Place.adicOfIrreducible hp).ResidueField :=
  TauCeti.Place.adicOfIrreducibleResidueFieldEquiv hp

/-- Every polynomial over $F$ is integral at every finite place `adicOfIrreducible hp` of
$F(X)$. -/
theorem ratFuncPoly_mem_adicIntegers {p : F[X]} (hp : Irreducible p) (q : F[X]) :
    algebraMap F[X] (RatFunc F) q ∈ (TauCeti.Place.adicOfIrreducible hp).integers := by
  rw [TauCeti.Place.adicOfIrreducible_def]
  exact TauCeti.Place.algebraMap_mem_integers_ofPrime F (RatFunc F) _ q

private lemma adicOfPrime_residue_algebraMap {p : F[X]} (hp : Irreducible p) (q : F[X]) :
    ∀ (P : TauCeti.Place F (RatFunc F))
      (hP : P = TauCeti.Place.ofPrime F (RatFunc F)
        (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp))
      (hqm : algebraMap F[X] (RatFunc F) q ∈ P.integers),
      AlgEquiv.cast (R := F) hP.symm
        (algebraMap F[X]
          (TauCeti.Place.ofPrime F (RatFunc F)
            (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp)).ResidueField q) =
        IsLocalRing.residue P.integers ⟨algebraMap F[X] (RatFunc F) q, hqm⟩ := by
  rintro _ rfl hqm
  rw [TauCeti.Place.algebraMap_residueField]
  rfl

/-- Evaluation of `adjoinRootEquivResidueField hp` on `AdjoinRoot.mk p q` returns the residue of
`q` in `(TauCeti.Place.adicOfIrreducible hp).ResidueField`. -/
@[simp, grind =] theorem adjoinRootEquivResidueField_mk {p : F[X]} (hp : Irreducible p)
    (q : F[X]) :
    adjoinRootEquivResidueField hp (AdjoinRoot.mk p q) =
      IsLocalRing.residue (TauCeti.Place.adicOfIrreducible hp).integers
        ⟨algebraMap F[X] (RatFunc F) q, ratFuncPoly_mem_adicIntegers hp q⟩ := by
  change TauCeti.Place.adicOfIrreducibleResidueFieldEquiv hp
      (Ideal.Quotient.mk (Ideal.span {p}) q) = _
  rw [TauCeti.Place.adicOfIrreducibleResidueFieldEquiv_mk]
  exact adicOfPrime_residue_algebraMap hp q _ (TauCeti.Place.adicOfIrreducible_def hp) _

/-- Inverse evaluation of `adjoinRootEquivResidueField hp` on the residue of a polynomial `q`
recovers `AdjoinRoot.mk p q`. -/
@[simp, grind =] theorem adjoinRootEquivResidueField_symm_residue {p : F[X]} (hp : Irreducible p)
    (q : F[X]) :
    (adjoinRootEquivResidueField hp).symm
        (IsLocalRing.residue (TauCeti.Place.adicOfIrreducible hp).integers
          ⟨algebraMap F[X] (RatFunc F) q, ratFuncPoly_mem_adicIntegers hp q⟩) =
      AdjoinRoot.mk p q := by
  rw [← adjoinRootEquivResidueField_mk hp q, AlgEquiv.symm_apply_apply]

/-- Embed a nonzero polynomial $q \in F[X]$ into $(F(X))^\times$. -/
noncomputable def ratFuncPolyUnit {q : F[X]} (hq : q ≠ 0) : (RatFunc F)ˣ :=
  Units.mk0 (algebraMap F[X] (RatFunc F) q) (RatFunc.algebraMap_ne_zero hq)

/-- Coercion of `ratFuncPolyUnit hq` to $F(X)$. -/
@[simp, grind =] theorem coe_ratFuncPolyUnit {q : F[X]} (hq : q ≠ 0) :
    (ratFuncPolyUnit hq : RatFunc F) = algebraMap F[X] (RatFunc F) q := by rfl

/-- Any polynomial $q \in F[X]$ not divisible by an irreducible $p$ maps to a unit in
$\mathcal{O}_{v_p}$. -/
theorem ratFuncPoly_isUnit_adicIntegers {p q : F[X]} (hp : Irreducible p) (hdvd : ¬ p ∣ q) :
    IsUnit (⟨algebraMap F[X] (RatFunc F) q, ratFuncPoly_mem_adicIntegers hp q⟩ :
      (TauCeti.Place.adicOfIrreducible hp).integers) := by
  have hnot_lt : ¬ (TauCeti.Place.adicOfIrreducible hp).valuation
      (algebraMap F[X] (RatFunc F) q) < 1 := by
    rw [TauCeti.Place.adicOfIrreducible_def, TauCeti.Place.valuation_ofPrime_algebraMap_lt_one_iff,
      IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal, Ideal.mem_span_singleton]
    exact hdvd
  have hle : (TauCeti.Place.adicOfIrreducible hp).valuation
      (algebraMap F[X] (RatFunc F) q) ≤ 1 :=
    (TauCeti.Place.adicOfIrreducible hp).mem_integers_iff.mp (ratFuncPoly_mem_adicIntegers hp q)
  exact (TauCeti.Place.isUnit_iff_valuation_eq_one _).mpr (le_antisymm hle (not_lt.mp hnot_lt))

/-- An irreducible polynomial $p \in F[X]$ is a uniformizer (irreducible element) in
$\mathcal{O}_{v_p}$. -/
theorem ratFuncPoly_irreducible_adicIntegers {p : F[X]} (hp : Irreducible p) :
    Irreducible (⟨algebraMap F[X] (RatFunc F) p, ratFuncPoly_mem_adicIntegers hp p⟩ :
      (TauCeti.Place.adicOfIrreducible hp).integers) :=
  (TauCeti.Place.adicOfIrreducible hp).irreducible_of_isUniformizer
    (TauCeti.Place.isUniformizer_adicOfIrreducible hp)

/-- The finite-place tame residue homomorphism
$\partial_p : K_{n+1}^{\mathrm{M}}(F(X)) \to_+ K_n^{\mathrm{M}}(\mathrm{AdjoinRoot}\; p)$
attached to an irreducible polynomial $p \in F[X]$. -/
noncomputable def ratFuncTame {p : F[X]} (hp : Irreducible p) (n : ℕ) :
    MilnorKGroup (RatFunc F) (n + 1) →+ MilnorKGroup (AdjoinRoot p) n :=
  (MilnorKGroup.map n (adjoinRootEquivResidueField hp).symm.toRingHom).comp
    (dvrTame (TauCeti.Place.adicOfIrreducible hp).integers (RatFunc F) n)

/-- Unfolding lemma for `PaperLib.MilnorK.ratFuncTame`. -/
theorem ratFuncTame_def {p : F[X]} (hp : Irreducible p) (n : ℕ)
    (x : MilnorKGroup (RatFunc F) (n + 1)) :
    ratFuncTame hp n x =
      MilnorKGroup.map n (adjoinRootEquivResidueField hp).symm.toRingHom
        (dvrTame (TauCeti.Place.adicOfIrreducible hp).integers (RatFunc F) n x) := by
  rfl

/-- The finite-place specialization homomorphism
$s_p : K_n^{\mathrm{M}}(F(X)) \to_+ K_n^{\mathrm{M}}(\mathrm{AdjoinRoot}\; p)$
attached to an irreducible polynomial $p \in F[X]$. -/
noncomputable def ratFuncSpec {p : F[X]} (hp : Irreducible p) (n : ℕ) :
    MilnorKGroup (RatFunc F) n →+ MilnorKGroup (AdjoinRoot p) n :=
  (MilnorKGroup.map n (adjoinRootEquivResidueField hp).symm.toRingHom).comp
    (dvrSpec (TauCeti.Place.adicOfIrreducible hp).integers (RatFunc F)
      ⟨algebraMap F[X] (RatFunc F) p, ratFuncPoly_mem_adicIntegers hp p⟩
      (ratFuncPoly_irreducible_adicIntegers hp) n)

/-- Unfolding lemma for `PaperLib.MilnorK.ratFuncSpec`. -/
theorem ratFuncSpec_def {p : F[X]} (hp : Irreducible p) (n : ℕ)
    (x : MilnorKGroup (RatFunc F) n) :
    ratFuncSpec hp n x =
      MilnorKGroup.map n (adjoinRootEquivResidueField hp).symm.toRingHom
        (dvrSpec (TauCeti.Place.adicOfIrreducible hp).integers (RatFunc F)
          ⟨algebraMap F[X] (RatFunc F) p, ratFuncPoly_mem_adicIntegers hp p⟩
          (ratFuncPoly_irreducible_adicIntegers hp) n x) := by
  rfl

/-- `ratFuncTame` vanishes on symbols coming from $K_{n+1}^{\mathrm{M}}(F)$. -/
theorem ratFuncTame_map_const {p : F[X]} (hp : Irreducible p) (n : ℕ)
    (x : MilnorKGroup F (n + 1)) :
    ratFuncTame hp n (MilnorKGroup.map (n + 1) (algebraMap F (RatFunc F)) x) = 0 := by
  have hcomp : MilnorKGroup.map (n + 1) (algebraMap F (RatFunc F)) x =
      MilnorKGroup.map (n + 1)
        (algebraMap (TauCeti.Place.adicOfIrreducible hp).integers (RatFunc F))
        (MilnorKGroup.map (n + 1)
          (algebraMap F (TauCeti.Place.adicOfIrreducible hp).integers) x) := by
    rw [← AddMonoidHom.comp_apply, ← MilnorKGroup.map_comp]
    rfl
  rw [ratFuncTame_def, hcomp, dvrTame_map_units, map_zero]

end

/-- $X^{-1}$ lies in the valuation ring $\mathcal{O}_{v_\infty}$ of the place at infinity. -/
theorem invX_mem_inftyIntegers (F : Type*) [Field F] :
    (RatFunc.X : RatFunc F)⁻¹ ∈ (TauCeti.Place.infty F).integers := by
  rw [(TauCeti.Place.infty F).mem_integers_iff_ord_nonneg, TauCeti.Place.ord_inv,
    TauCeti.Place.ord_infty, RatFunc.intDegree_X, neg_neg]
  omega

/-- $X^{-1}$ is a uniformizer (irreducible element) in $\mathcal{O}_{v_\infty}$. -/
theorem invX_irreducible_inftyIntegers (F : Type*) [Field F] :
    Irreducible (⟨(RatFunc.X : RatFunc F)⁻¹, invX_mem_inftyIntegers F⟩ :
      (TauCeti.Place.infty F).integers) :=
  (TauCeti.Place.infty F).irreducible_of_isUniformizer (TauCeti.Place.isUniformizer_infty)

/-- The tame residue homomorphism at the place at infinity,
$\partial_\infty : K_{n+1}^{\mathrm{M}}(F(X)) \to_+ K_n^{\mathrm{M}}(F)$. -/
noncomputable def ratFuncInftyTame (F : Type*) [Field F] (n : ℕ) :
    MilnorKGroup (RatFunc F) (n + 1) →+ MilnorKGroup F n :=
  (MilnorKGroup.map n (TauCeti.Place.inftyResidueFieldEquiv F).symm.toRingHom).comp
    (dvrTame (TauCeti.Place.infty F).integers (RatFunc F) n)

/-- Unfolding lemma for `PaperLib.MilnorK.ratFuncInftyTame`. -/
theorem ratFuncInftyTame_def (F : Type*) [Field F] (n : ℕ)
    (x : MilnorKGroup (RatFunc F) (n + 1)) :
    ratFuncInftyTame F n x =
      MilnorKGroup.map n (TauCeti.Place.inftyResidueFieldEquiv F).symm.toRingHom
        (dvrTame (TauCeti.Place.infty F).integers (RatFunc F) n x) := by
  rfl

/-- The specialization homomorphism at infinity $s_\infty : K_n^{\mathrm{M}}(F(X)) \to_+
K_n^{\mathrm{M}}(F)$ attached to the uniformizer $X^{-1}$, providing a canonical retraction to
$K_n^{\mathrm{M}}(F) \to K_n^{\mathrm{M}}(F(X))$. -/
noncomputable def ratFuncInftySpec (F : Type*) [Field F] (n : ℕ) :
    MilnorKGroup (RatFunc F) n →+ MilnorKGroup F n :=
  (MilnorKGroup.map n (TauCeti.Place.inftyResidueFieldEquiv F).symm.toRingHom).comp
    (dvrSpec (TauCeti.Place.infty F).integers (RatFunc F)
      ⟨(RatFunc.X : RatFunc F)⁻¹, invX_mem_inftyIntegers F⟩
      (invX_irreducible_inftyIntegers F) n)

/-- Unfolding lemma for `PaperLib.MilnorK.ratFuncInftySpec`. -/
theorem ratFuncInftySpec_def (F : Type*) [Field F] (n : ℕ) (x : MilnorKGroup (RatFunc F) n) :
    ratFuncInftySpec F n x =
      MilnorKGroup.map n (TauCeti.Place.inftyResidueFieldEquiv F).symm.toRingHom
        (dvrSpec (TauCeti.Place.infty F).integers (RatFunc F)
          ⟨(RatFunc.X : RatFunc F)⁻¹, invX_mem_inftyIntegers F⟩
          (invX_irreducible_inftyIntegers F) n x) := by
  rfl

/-- `ratFuncInftyTame` vanishes on symbols coming from $K_{n+1}^{\mathrm{M}}(F)$. -/
theorem ratFuncInftyTame_map_const (F : Type*) [Field F] (n : ℕ)
    (x : MilnorKGroup F (n + 1)) :
    ratFuncInftyTame F n (MilnorKGroup.map (n + 1) (algebraMap F (RatFunc F)) x) = 0 := by
  have hcomp : MilnorKGroup.map (n + 1) (algebraMap F (RatFunc F)) x =
      MilnorKGroup.map (n + 1) (algebraMap (TauCeti.Place.infty F).integers (RatFunc F))
        (MilnorKGroup.map (n + 1) (algebraMap F (TauCeti.Place.infty F).integers) x) := by
    rw [← AddMonoidHom.comp_apply, ← MilnorKGroup.map_comp]
    rfl
  rw [ratFuncInftyTame_def, hcomp, dvrTame_map_units, map_zero]

/-- `ratFuncInftySpec` is a left inverse to $K_n^{\mathrm{M}}(F) \to K_n^{\mathrm{M}}(F(X))$. -/
@[grind =] theorem ratFuncInftySpec_map_const (F : Type*) [Field F] (n : ℕ)
    (x : MilnorKGroup F n) :
    ratFuncInftySpec F n (MilnorKGroup.map n (algebraMap F (RatFunc F)) x) = x := by
  have hcomp : MilnorKGroup.map n (algebraMap F (RatFunc F)) x =
      MilnorKGroup.map n (algebraMap (TauCeti.Place.infty F).integers (RatFunc F))
        (MilnorKGroup.map n (algebraMap F (TauCeti.Place.infty F).integers) x) := by
    rw [← AddMonoidHom.comp_apply, ← MilnorKGroup.map_comp]
    rfl
  rw [ratFuncInftySpec_def, hcomp, dvrSpec_map_units, ← AddMonoidHom.comp_apply,
    ← MilnorKGroup.map_comp, ← AddMonoidHom.comp_apply, ← MilnorKGroup.map_comp]
  have hid : ((TauCeti.Place.inftyResidueFieldEquiv F).symm.toRingHom.comp
      (IsLocalRing.residue (TauCeti.Place.infty F).integers)).comp
      (algebraMap F (TauCeti.Place.infty F).integers) = RingHom.id F := by
    ext c
    change (TauCeti.Place.inftyResidueFieldEquiv F).symm
      (IsLocalRing.residue (TauCeti.Place.infty F).integers
        (algebraMap F (TauCeti.Place.infty F).integers c)) = c
    rw [← IsLocalRing.ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F (TauCeti.Place.infty F).integers
        (TauCeti.Place.infty F).ResidueField,
      ← TauCeti.Place.inftyResidueFieldEquiv_apply, AlgEquiv.symm_apply_apply]
  rw [hid, MilnorKGroup.map_id, AddMonoidHom.id_apply]

/-- The map $K_n^{\mathrm{M}}(F) \to K_n^{\mathrm{M}}(F(X))$ is injective for all
$n \in \mathbb{N}$. -/
theorem ratFuncMap_injective (F : Type*) [Field F] (n : ℕ) :
    Function.Injective (MilnorKGroup.map n (algebraMap F (RatFunc F))) :=
  Function.LeftInverse.injective (ratFuncInftySpec_map_const F n)

section

variable {F : Type*} [Field F]

/-- `ratFuncSpec` on constants agrees with $K_n^{\mathrm{M}}(F) \to
K_n^{\mathrm{M}}(\mathrm{AdjoinRoot}\; p)$. -/
@[grind =] theorem ratFuncSpec_map_const {p : F[X]} (hp : Irreducible p) (n : ℕ)
    (x : MilnorKGroup F n) :
    ratFuncSpec hp n (MilnorKGroup.map n (algebraMap F (RatFunc F)) x) =
      MilnorKGroup.map n (AdjoinRoot.of p) x := by
  have hcomp : MilnorKGroup.map n (algebraMap F (RatFunc F)) x =
      MilnorKGroup.map n (algebraMap (TauCeti.Place.adicOfIrreducible hp).integers (RatFunc F))
        (MilnorKGroup.map n (algebraMap F (TauCeti.Place.adicOfIrreducible hp).integers) x) := by
    rw [← AddMonoidHom.comp_apply, ← MilnorKGroup.map_comp]
    rfl
  rw [ratFuncSpec_def, hcomp, dvrSpec_map_units, ← AddMonoidHom.comp_apply,
    ← MilnorKGroup.map_comp, ← AddMonoidHom.comp_apply, ← MilnorKGroup.map_comp]
  congr 2; ext c
  change (adjoinRootEquivResidueField hp).symm
    (IsLocalRing.residue (TauCeti.Place.adicOfIrreducible hp).integers
      (algebraMap F (TauCeti.Place.adicOfIrreducible hp).integers c)) = AdjoinRoot.of p c
  rw [← IsLocalRing.ResidueField.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply F (TauCeti.Place.adicOfIrreducible hp).integers
      (TauCeti.Place.adicOfIrreducible hp).ResidueField,
    AlgEquiv.commutes]
  rfl

/-- Evaluation of `ratFuncTame` on a symbol `{r_0, ..., r_{n-1}, p}` where none of the
polynomials $r_i$ is divisible by $p$ returns `{\bar{r}_0, ..., \bar{r}_{n-1}}`. -/
theorem ratFuncTame_symbolSnoc_polynomial {p : F[X]} (hp : Irreducible p) {n : ℕ}
    (r : Fin n → F[X]) (hr : ∀ i, ¬ p ∣ r i) :
    ratFuncTame hp n (symbol (Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
        (fun i ↦ ratFuncPolyUnit (q := r i) (fun h0 ↦ hr i (h0 ▸ dvd_zero p)))
        (ratFuncPolyUnit hp.ne_zero))) =
      symbol fun i ↦ (ratFuncPoly_isUnit_adicIntegers hp (hr i)).unit.map
        (RingHom.comp (adjoinRootEquivResidueField hp).symm.toRingHom
          (IsLocalRing.residue (TauCeti.Place.adicOfIrreducible hp).integers) : _ →* _) := by
  let R := (TauCeti.Place.adicOfIrreducible hp).integers
  let u : Fin n → Rˣ := fun i ↦ (ratFuncPoly_isUnit_adicIntegers hp (hr i)).unit
  have hsnoc : Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
        (fun i ↦ ratFuncPolyUnit (q := r i) (fun h0 ↦ hr i (h0 ▸ dvd_zero p)))
        (ratFuncPolyUnit hp.ne_zero) =
      Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
        (fun i ↦ Units.map (algebraMap R (RatFunc F) : R →* RatFunc F) (u i))
        (Units.mk0 (algebraMap R (RatFunc F)
          (⟨algebraMap F[X] (RatFunc F) p, ratFuncPoly_mem_adicIntegers hp p⟩ : R))
          (RatFunc.algebraMap_ne_zero hp.ne_zero)) := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [u]
  rw [ratFuncTame_def, hsnoc,
    dvrTame_symbolSnoc_units_irreducible (ratFuncPoly_irreducible_adicIntegers hp)
      (RatFunc.algebraMap_ne_zero hp.ne_zero) u,
    MilnorKGroup.map_symbol]
  congr 1

/-- Evaluation of `ratFuncTame hp n` on `{r_0, ..., r_{n-1}, p}` when $p$ is irreducible and
$p \nmid r_i$, in terms of `AdjoinRoot.mk p (r i)`. -/
theorem ratFuncTame_symbolSnoc_polynomial_mk {p : F[X]} (hp : Irreducible p) {n : ℕ}
    (r : Fin n → F[X]) (hr : ∀ i, ¬ p ∣ r i) :
    let _inst : Fact (Irreducible p) := ⟨hp⟩
    ratFuncTame hp n (symbol (Fin.snoc (α := fun _ ↦ (RatFunc F)ˣ)
        (fun i ↦ ratFuncPolyUnit (q := r i) (fun h0 ↦ hr i (h0 ▸ dvd_zero p)))
        (ratFuncPolyUnit hp.ne_zero))) =
      symbol fun i ↦ Units.mk0 (AdjoinRoot.mk p (r i)) (fun h0 ↦
        hr i (AdjoinRoot.mk_eq_zero.mp h0)) := by
  intro _inst
  rw [ratFuncTame_symbolSnoc_polynomial hp r hr]
  congr 1; funext i; apply Units.ext
  change ((adjoinRootEquivResidueField hp).symm
      (IsLocalRing.residue (TauCeti.Place.adicOfIrreducible hp).integers
        ⟨algebraMap F[X] (RatFunc F) (r i), ratFuncPoly_mem_adicIntegers hp (r i)⟩)) =
      AdjoinRoot.mk p (r i)
  rw [adjoinRootEquivResidueField_symm_residue]

/-- `ratFuncTame hp n` vanishes on any symbol whose entries all have valuation $1$ (order $0$)
at `adicOfIrreducible hp`. -/
theorem ratFuncTame_eq_zero_of_forall_mem_adicUnits {p : F[X]} (hp : Irreducible p) {n : ℕ}
    (u : Fin (n + 1) → (RatFunc F)ˣ)
    (hu : ∀ i, ∃ v : (TauCeti.Place.adicOfIrreducible hp).integersˣ,
      (u i : RatFunc F) = (v : RatFunc F)) :
    ratFuncTame hp n (symbol u) = 0 := by
  choose v hv using hu
  have hu' : u = fun i ↦ Units.map
      (algebraMap (TauCeti.Place.adicOfIrreducible hp).integers (RatFunc F) : _ →* _) (v i) := by
    ext i; exact hv i
  rw [ratFuncTame_def, hu', ← MilnorKGroup.map_symbol, dvrTame_map_units, map_zero]

/-- `ratFuncTame hp n` vanishes on symbols of polynomials none of which is divisible by $p$. -/
theorem ratFuncTame_symbol_polynomial_of_not_dvd {p : F[X]} (hp : Irreducible p) {n : ℕ}
    (q : Fin (n + 1) → F[X]) (hq : ∀ i, ¬ p ∣ q i) :
    ratFuncTame hp n
        (symbol fun i ↦ ratFuncPolyUnit (q := q i) (fun h0 ↦ hq i (h0 ▸ dvd_zero p))) =
      0 := by
  refine ratFuncTame_eq_zero_of_forall_mem_adicUnits hp _ fun i ↦ ?_
  exact ⟨(ratFuncPoly_isUnit_adicIntegers hp (hq i)).unit, rfl⟩

/-- Every $K_{n+1}^{\mathrm{M}}(F(X))$ element has finite support under `ratFuncTame` across all
monic irreducible polynomials $p \in F[X]$. -/
theorem ratFuncTame_finite_support {n : ℕ} (x : MilnorKGroup (RatFunc F) (n + 1)) :
    {p : {p : F[X] // p.Monic ∧ Irreducible p} | ratFuncTame p.2.2 n x ≠ 0}.Finite := by
  have hmem : x ∈ AddSubgroup.closure (Set.range (symbol (R := RatFunc F) (n := n + 1))) := by
    rw [span_symbol_eq_top]; trivial
  induction hmem using AddSubgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨u, rfl⟩ := hx
    let S : Set {p : F[X] // p.Monic ∧ Irreducible p} :=
      ⋃ i : Fin (n + 1), {p | p.1 ∣ (u i : RatFunc F).num ∨ p.1 ∣ (u i : RatFunc F).denom}
    have hSfin : S.Finite := Set.finite_iUnion fun i ↦ by
      have hnum : (u i : RatFunc F).num ≠ 0 := RatFunc.num_ne_zero (u i).ne_zero
      have hden : (u i : RatFunc F).denom ≠ 0 := (u i : RatFunc F).denom_ne_zero
      have : Finite (u i : RatFunc F).num.Factors := Polynomial.Factors.finite hnum
      have : Finite (u i : RatFunc F).denom.Factors := Polynomial.Factors.finite hden
      have hsub : {p : {p : F[X] // p.Monic ∧ Irreducible p} |
          p.1 ∣ (u i : RatFunc F).num ∨ p.1 ∣ (u i : RatFunc F).denom} ⊆
          (Set.range fun q : (u i : RatFunc F).num.Factors ↦
              (⟨q.1, q.2.2.1, q.2.1⟩ : {p : F[X] // p.Monic ∧ Irreducible p})) ∪
            (Set.range fun q : (u i : RatFunc F).denom.Factors ↦
              (⟨q.1, q.2.2.1, q.2.1⟩ : {p : F[X] // p.Monic ∧ Irreducible p})) := by
        rintro ⟨p, hpm, hpi⟩ (hd | hd)
        · exact Or.inl ⟨⟨p, hpi, hpm, hd⟩, rfl⟩
        · exact Or.inr ⟨⟨p, hpi, hpm, hd⟩, rfl⟩
      exact ((Set.finite_range _).union (Set.finite_range _)).subset hsub
    refine hSfin.subset fun p hp ↦ ?_
    by_contra hpS
    simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_or] at hpS
    apply hp
    refine ratFuncTame_eq_zero_of_forall_mem_adicUnits p.2.2 u fun i ↦ ?_
    let R := (TauCeti.Place.adicOfIrreducible p.2.2).integers
    let hnum_u : Rˣ := (ratFuncPoly_isUnit_adicIntegers p.2.2 (hpS i).1).unit
    let hden_u : Rˣ := (ratFuncPoly_isUnit_adicIntegers p.2.2 (hpS i).2).unit
    refine ⟨hnum_u * hden_u⁻¹, ?_⟩
    have h1 : (hnum_u : RatFunc F) = algebraMap F[X] (RatFunc F) (u i : RatFunc F).num := rfl
    have h2 : (hden_u : RatFunc F) = algebraMap F[X] (RatFunc F) (u i : RatFunc F).denom := rfl
    have h3 : ((hnum_u * hden_u⁻¹ : Rˣ) : RatFunc F) =
        (Units.map (algebraMap R (RatFunc F) : R →* RatFunc F) (hnum_u * hden_u⁻¹) : RatFunc F) :=
      rfl
    rw [h3, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    change (u i : RatFunc F) = (hnum_u : RatFunc F) * (hden_u : RatFunc F)⁻¹
    rw [h1, h2, ← div_eq_mul_inv, RatFunc.num_div_denom]
  | zero => simp
  | add _ _ _ _ iha ihb =>
    refine (iha.union ihb).subset fun p hp ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hp (by rw [map_add, hnot.1, hnot.2, add_zero])
  | neg _ _ iha =>
    simpa [map_neg] using iha

end

end RationalPlaces

section TameSumAndFiltration

/-- The **total finite tame residue homomorphism**
$$\bigoplus_{\pi} \partial_\pi : K_{n+1}^{\mathrm{M}}(F(X)) \longrightarrow_+
\bigoplus_{\pi \text{ monic irred}} K_n^{\mathrm{M}}(\mathrm{AdjoinRoot}\; \pi).$$ -/
noncomputable def ratFuncTameSum (F : Type*) [Field F] (n : ℕ) :
    MilnorKGroup (RatFunc F) (n + 1) →+
      ⨁ p : {p : F[X] // p.Monic ∧ Irreducible p}, MilnorKGroup (AdjoinRoot p.1) n where
  toFun x :=
    { toFun := fun p ↦ ratFuncTame p.2.2 n x
      support' := by
        classical
        exact Trunc.mk ⟨(ratFuncTame_finite_support x).toFinset.val, fun p ↦ by
          simpa using em' _⟩ }
  map_zero' := by ext p; simp
  map_add' x y := by ext p; simp

/-- Componentwise evaluation of `ratFuncTameSum F n` at a monic irreducible polynomial $p$. -/
@[grind =] theorem ratFuncTameSum_apply (F : Type*) [Field F] (n : ℕ)
    (x : MilnorKGroup (RatFunc F) (n + 1)) (p : {p : F[X] // p.Monic ∧ Irreducible p}) :
    ratFuncTameSum F n x p = ratFuncTame p.2.2 n x := by
  rfl

/-- `ratFuncTameSum F n` vanishes on the image of $K_{n+1}^{\mathrm{M}}(F) \to
K_{n+1}^{\mathrm{M}}(F(X))$. -/
theorem ratFuncTameSum_map_const (F : Type*) [Field F] (n : ℕ)
    (x : MilnorKGroup F (n + 1)) :
    ratFuncTameSum F n (MilnorKGroup.map (n + 1) (algebraMap F (RatFunc F)) x) = 0 := by
  ext p
  rw [ratFuncTameSum_apply, ratFuncTame_map_const, DFinsupp.zero_apply]

/-- **Milnor's polynomial-degree filtration** $L_d \subseteq K_n^{\mathrm{M}}(F(X))$, generated by
symbols $\{q_0, \dots, q_{n-1}\}$ where each $q_i \in F[X] \setminus \{0\}$ has degree $\le d$.
-/
noncomputable def ratFuncDegreeFiltration (F : Type*) [Field F] (n d : ℕ) :
    AddSubgroup (MilnorKGroup (RatFunc F) n) :=
  AddSubgroup.closure
    {x | ∃ u : Fin n → (RatFunc F)ˣ,
      (∀ i, ∃ q : F[X], q ≠ 0 ∧ q.natDegree ≤ d ∧
        (u i : RatFunc F) = algebraMap F[X] (RatFunc F) q) ∧ x = symbol u}

/-- Unfolding lemma for `PaperLib.MilnorK.ratFuncDegreeFiltration`. -/
theorem ratFuncDegreeFiltration_def (F : Type*) [Field F] (n d : ℕ) :
    ratFuncDegreeFiltration F n d = AddSubgroup.closure
      {x | ∃ u : Fin n → (RatFunc F)ˣ,
        (∀ i, ∃ q : F[X], q ≠ 0 ∧ q.natDegree ≤ d ∧
          (u i : RatFunc F) = algebraMap F[X] (RatFunc F) q) ∧ x = symbol u} := by
  rfl

/-- Monotonicity of `ratFuncDegreeFiltration` in the degree bound $d$. -/
theorem ratFuncDegreeFiltration_mono (F : Type*) [Field F] (n : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    ratFuncDegreeFiltration F n d₁ ≤ ratFuncDegreeFiltration F n d₂ :=
  AddSubgroup.closure_mono fun _ ⟨u, hu, hx⟩ ↦
    ⟨u, fun i ↦ let ⟨q, hq0, hqd, hqu⟩ := hu i; ⟨q, hq0, hqd.trans h, hqu⟩, hx⟩

/-- Multilinearity lifting from a generating set `S` to `Subgroup.closure S` inside any additive
subgroup $H \le K_n^{\mathrm{M}}(R)$. -/
theorem symbol_mem_closure_of_forall_mem_subgroup_closure {R : Type*} [CommRing R]
    {n : ℕ} (S : Set Rˣ) (H : AddSubgroup (MilnorKGroup R n))
    (hgen : ∀ v : Fin n → Rˣ, (∀ i, v i ∈ S) → symbol v ∈ H) :
    ∀ u : Fin n → Rˣ, (∀ i, u i ∈ Subgroup.closure S) → symbol u ∈ H := by
  suffices h : ∀ (m : ℕ) (_hm : m ≤ n) (u : Fin n → Rˣ),
      (∀ i : Fin n, i.1 < m → u i ∈ S) →
      (∀ i : Fin n, m ≤ i.1 → u i ∈ Subgroup.closure S) → symbol u ∈ H by
    intro u hu
    exact h 0 (Nat.zero_le n) u (fun i hi ↦ absurd hi (Nat.not_lt_zero _)) (fun i _ ↦ hu i)
  intro m hm
  induction hd : n - m generalizing m with
  | zero =>
    intro u hlt _
    exact hgen u fun i ↦ hlt i (by omega)
  | succ k ih =>
    intro u hlt hge
    let idx : Fin n := ⟨m, by omega⟩
    have hidx : u idx ∈ Subgroup.closure S := hge idx le_rfl
    have hstep : ∀ w : Rˣ, w ∈ Subgroup.closure S → symbol (Function.update u idx w) ∈ H := by
      intro w hw
      induction hw using Subgroup.closure_induction with
      | mem z hz =>
        refine ih (m + 1) (by omega) (by omega) (Function.update u idx z) ?_ ?_
        · intro i hi
          by_cases hmi : i = idx
          · subst hmi; simp [hz]
          · rw [Function.update_of_ne hmi]
            exact hlt i (by have : i.1 ≠ m := fun h ↦ hmi (Fin.ext h); omega)
        · intro i hi
          have hne : i ≠ idx := fun h ↦ by subst h; simp [idx] at hi
          rw [Function.update_of_ne hne]
          exact hge i (by omega)
      | one => rw [symbol_update_one]; exact H.zero_mem
      | mul a b _ _ iha ihb =>
        rw [symbol_update_mul]; exact H.add_mem iha ihb
      | inv a _ iha =>
        rw [symbol_update_inv]; exact H.neg_mem iha
    simpa [Function.update_eq_self] using hstep (u idx) hidx

/-- The degree-zero piece of Milnor's filtration equals the image of $K_n^{\mathrm{M}}(F) \to
K_n^{\mathrm{M}}(F(X))$. -/
theorem ratFuncDegreeFiltration_zero (F : Type*) [Field F] (n : ℕ) :
    ratFuncDegreeFiltration F n 0 =
      (MilnorKGroup.map n (algebraMap F (RatFunc F))).range := by
  refine le_antisymm ?_ ?_
  · dsimp only [ratFuncDegreeFiltration]
    rw [AddSubgroup.closure_le]
    rintro _ ⟨u, hu, rfl⟩
    choose q hq0 hqdeg hqu using hu
    have hconst : ∀ i, ∃ c : Fˣ, u i = Units.map (algebraMap F (RatFunc F) : F →* _) c := by
      intro i
      obtain ⟨c, hqc⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp (hqdeg i))
      have hc0 : c ≠ 0 := fun hc ↦ hq0 i (by rw [← hqc, hc, Polynomial.C_0])
      refine ⟨Units.mk0 c hc0, Units.ext ?_⟩
      rw [hqu i, ← hqc, RatFunc.algebraMap_C]
      rfl
    choose c hc using hconst
    refine ⟨symbol c, ?_⟩
    rw [MilnorKGroup.map_symbol]
    congr 1; funext i; exact (hc i).symm
  · rintro _ ⟨x, rfl⟩
    have hmem : x ∈ AddSubgroup.closure (Set.range (symbol (R := F) (n := n))) := by
      rw [span_symbol_eq_top]; trivial
    induction hmem using AddSubgroup.closure_induction with
    | mem _ hy =>
      obtain ⟨v, rfl⟩ := hy
      rw [MilnorKGroup.map_symbol]
      refine AddSubgroup.subset_closure ⟨_, fun i ↦ ?_, rfl⟩
      refine ⟨Polynomial.C (v i : F), Polynomial.C_ne_zero.mpr (v i).ne_zero,
        by simp, by simp [RatFunc.algebraMap_C]⟩
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | add _ _ _ _ iha ihb => rw [map_add]; exact AddSubgroup.add_mem _ iha ihb
    | neg _ _ iha => rw [map_neg]; exact AddSubgroup.neg_mem _ iha

/-- The degree filtration `ratFuncDegreeFiltration F n` exhausts $K_n^{\mathrm{M}}(F(X))$. -/
theorem iSup_ratFuncDegreeFiltration (F : Type*) [Field F] (n : ℕ) :
    ⨆ d : ℕ, ratFuncDegreeFiltration F n d = ⊤ := by
  rw [eq_top_iff]; rintro x -
  have hmem : x ∈ AddSubgroup.closure (Set.range (symbol (R := RatFunc F) (n := n))) := by
    rw [span_symbol_eq_top]; trivial
  induction hmem using AddSubgroup.closure_induction with
  | mem _ hy =>
    obtain ⟨u, rfl⟩ := hy
    let D : ℕ :=
      Finset.univ.sup fun i : Fin n ↦ max (u i : RatFunc F).num.natDegree
        (u i : RatFunc F).denom.natDegree
    refine AddSubgroup.mem_iSup_of_mem D ?_
    let S : Set (RatFunc F)ˣ :=
      {w | ∃ q : F[X], q ≠ 0 ∧ q.natDegree ≤ D ∧
        (w : RatFunc F) = algebraMap F[X] (RatFunc F) q}
    refine symbol_mem_closure_of_forall_mem_subgroup_closure S (ratFuncDegreeFiltration F n D)
      (fun v hv ↦ AddSubgroup.subset_closure ⟨v, hv, rfl⟩) u fun i ↦ ?_
    have hnum_mem : ratFuncPolyUnit (RatFunc.num_ne_zero (u i).ne_zero) ∈ S :=
      ⟨_, RatFunc.num_ne_zero (u i).ne_zero,
        (le_max_left _ _).trans (Finset.le_sup
          (f := fun j : Fin n ↦ max (u j : RatFunc F).num.natDegree
            (u j : RatFunc F).denom.natDegree) (Finset.mem_univ i)), rfl⟩
    have hden_mem : ratFuncPolyUnit (u i : RatFunc F).denom_ne_zero ∈ S :=
      ⟨_, (u i : RatFunc F).denom_ne_zero,
        (le_max_right _ _).trans (Finset.le_sup
          (f := fun j : Fin n ↦ max (u j : RatFunc F).num.natDegree
            (u j : RatFunc F).denom.natDegree) (Finset.mem_univ i)), rfl⟩
    have hu_eq : u i = ratFuncPolyUnit (RatFunc.num_ne_zero (u i).ne_zero) *
        (ratFuncPolyUnit (u i : RatFunc F).denom_ne_zero)⁻¹ := by
      ext
      simp [← div_eq_mul_inv, RatFunc.num_div_denom]
    rw [hu_eq]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure hnum_mem)
      (Subgroup.inv_mem _ (Subgroup.subset_closure hden_mem))
  | zero => exact AddSubgroup.zero_mem _
  | add _ _ _ _ iha ihb => exact AddSubgroup.add_mem _ iha ihb
  | neg _ _ iha => exact AddSubgroup.neg_mem _ iha

private theorem listProd_perm_sign (R : Type*) [Field R] {n : ℕ} :
    ∀ {L₁ L₂ : List (Fin n)}, L₁.Perm L₂ → ∃ s : ℤˣ, ∀ u : Fin n → Rˣ,
      (L₁.map fun i ↦ ofUnit (u i)).prod = (s : ℤ) • (L₂.map fun i ↦ ofUnit (u i)).prod
  | _, _, .nil => ⟨1, fun _ ↦ by simp⟩
  | _, _, .cons x h => by
    obtain ⟨s, hs⟩ := listProd_perm_sign R h
    exact ⟨s, fun u ↦ by simp only [List.map_cons, List.prod_cons, hs u, mul_smul_comm]⟩
  | _, _, .swap x y l => ⟨-1, fun u ↦ by
    simp only [List.map_cons, List.prod_cons, Units.val_neg, Units.val_one, neg_smul, one_smul]
    rw [← mul_assoc, show ofUnit (u y) * ofUnit (u x) = -(ofUnit (u x) * ofUnit (u y)) from by
      simpa [coe_symbol₂] using congrArg Subtype.val (symbol₂_symm (u y) (u x)),
      neg_mul, mul_assoc]⟩
  | _, _, .trans h₁ h₂ => by
    obtain ⟨s₁, hs₁⟩ := listProd_perm_sign R h₁
    obtain ⟨s₂, hs₂⟩ := listProd_perm_sign R h₂
    refine ⟨s₁ * s₂, fun u ↦ ?_⟩
    rw [hs₁ u, hs₂ u, Units.val_mul, mul_smul]

/-- For any permutation $\sigma$ of $\mathrm{Fin}\; n$ and any field $F$, there exists a uniform
sign $s \in \mathbb{Z}^\times$ such that $\{u_{\sigma(0)}, \dots, u_{\sigma(n-1)}\} =
s \cdot \{u_0, \dots, u_{n-1}\}$ for all tuples $u : \mathrm{Fin}\; n \to F^\times$. -/
theorem exists_sign_perm {R : Type*} [Field R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ s : ℤˣ, ∀ u : Fin n → Rˣ, symbol (u ∘ σ) = (s : ℤ) • symbol u := by
  have hperm : ((List.finRange n).map σ).Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
      (List.nodup_finRange n)).mpr (fun i ↦ by
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨σ.symm i, by simp⟩)
  obtain ⟨s, hs⟩ := listProd_perm_sign R hperm
  refine ⟨s, fun u ↦ ?_⟩
  ext
  simpa only [coe_symbol, List.ofFn_eq_map, List.map_map, Function.comp_def, SetLike.val_smul]
    using hs u

end TameSumAndFiltration

end PaperLib.MilnorK
