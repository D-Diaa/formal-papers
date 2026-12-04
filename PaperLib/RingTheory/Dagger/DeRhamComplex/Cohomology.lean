module

public import PaperLib.RingTheory.Dagger.DeRhamComplex.ExteriorDiff
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Overconvergent de Rham Cohomology, Functoriality, and Degree Vanishing

Building on the presentation-independent overconvergent exterior calculus in
`PaperLib.RingTheory.Dagger.DeRhamComplex.ExteriorDiff`, this module constructs the
overconvergent de Rham cochain complex and cohomology of a `K`-dagger algebra `A` over a complete
ultrametric normed field `K`, establishes functoriality and degree vanishing above presentation
dimension, and provides nontriviality and vanishing witnesses on Monsky–Washnitzer algebras:

1. **Overconvergent de Rham complex and cohomology**: `Omega.deRhamDiff K A p` assembles into
   `Omega.deRhamComplex K A : CochainComplex (ModuleCat K) ℕ` with `Omega.deRhamComplexXIso`,
   `Omega.closedForms K A p`, `Omega.exactForms K A p`, `Omega.deRhamCohomology K A p`,
   `Omega.deRhamCohomology.mk K A p`, and `Omega.deRhamCohomology.closedQuotExactEquiv K A p`.
2. **Functoriality**: `f : A →ₐ[K] B` intertwines `extDeriv` and `exteriorDiff`, inducing
   `Omega.closedFormsMap f p`, universe-polymorphic cohomology pullbacks
   `Omega.deRhamCohomologyMap f p` (`Omega.deRhamCohomologyCongr`), and same-universe categorical
   cochain maps `Omega.deRhamComplexMap f` agreeing with `deRhamCohomologyMap` on homology.
3. **Degree vanishing and witnesses**: for `presentationDim K A < p`, both `⋀[A]^p (Omega K A)`
   and `deRhamCohomology K A p` vanish; concrete witnesses on `K⟨∅⟩†` and `K⟨X₀, X₁⟩†` verify
   `H^0_dR(K⟨∅⟩†/K) ≃ₗ[K] K`, nonvanishing of `d X₀ ∧ d X₁`, and top-degree vanishing.

## Main declarations

* `TauCeti.Dagger.Omega.deRhamDiff`, `TauCeti.Dagger.Omega.deRhamComplex`,
  `TauCeti.Dagger.Omega.deRhamComplex_def`, `TauCeti.Dagger.Omega.deRhamComplexXIso`,
  `TauCeti.Dagger.Omega.closedForms`, `TauCeti.Dagger.Omega.exactForms`,
  `TauCeti.Dagger.Omega.deRhamCohomology`, `TauCeti.Dagger.Omega.deRhamCohomology.mk`,
  `TauCeti.Dagger.Omega.deRhamCohomology.closedQuotExactEquiv`
* `TauCeti.Dagger.Omega.exteriorMap_extDeriv`, `TauCeti.Dagger.Omega.exteriorMap_exteriorDiff`,
  `TauCeti.Dagger.Omega.exteriorMap_comp_exteriorDiff`,
  `TauCeti.Dagger.Omega.exteriorPowerMap_comp_deRhamDiff`,
  `TauCeti.Dagger.Omega.closedFormsMap`, `TauCeti.Dagger.Omega.deRhamCohomologyMap`,
  `TauCeti.Dagger.Omega.deRhamCohomologyCongr`
* `TauCeti.Dagger.Omega.deRhamComplexMap`,
  `TauCeti.Dagger.Omega.homologyMap_deRhamComplexMap_eq`
* `TauCeti.Dagger.Omega.span_range_d_presentation_X`,
  `TauCeti.Dagger.Omega.subsingleton_exteriorPower_of_presentationDim_lt`,
  `TauCeti.Dagger.Omega.subsingleton_deRhamCohomology_of_presentationDim_lt`
* `TauCeti.Dagger.Omega.deRhamCohomologyZeroWashnitzerEmptyEquiv`,
  `TauCeti.Dagger.Omega.wedge_d_X_zero_one_ne_zero`,
  `TauCeti.Dagger.Omega.deRhamDiff_one_washnitzerFinTwo_ne_zero`
-/

public section

open CategoryTheory

namespace TauCeti.Dagger.Omega

/-! ### 1. Overconvergent de Rham complex, cohomology, functoriality, and degree vanishing -/

section DeRhamComplex

variable (K A : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]

/-- Degree-`p` overconvergent de Rham differential
`⋀[A]^p (Omega K A) →ₗ[K] ⋀[A]^(p + 1) (Omega K A)`. -/
noncomputable def deRhamDiff (p : ℕ) :
    (⋀[A]^p (Omega K A)) →ₗ[K] ⋀[A]^(p + 1) (Omega K A) where
  toFun ω := ⟨exteriorDiff K A ω.1, exteriorDiff_mem_exteriorPower ω.2⟩
  map_add' ω₁ ω₂ := Subtype.ext (map_add (exteriorDiff K A) ω₁.1 ω₂.1)
  map_smul' c ω := Subtype.ext ((exteriorDiff K A).map_smul c ω.1)

/-- Underlying exterior-algebra element of `deRhamDiff K A p ω` is `exteriorDiff K A ω.1`. -/
@[simp, grind =]
theorem coe_deRhamDiff (p : ℕ) (ω : ⋀[A]^p (Omega K A)) :
    (deRhamDiff K A p ω : ExteriorAlgebra A (Omega K A)) = exteriorDiff K A ω.1 :=
  (rfl)

/-- Pointwise square-zero law `d^{p+1} (d^p ω) = 0` for `deRhamDiff`. -/
@[simp, grind =]
theorem deRhamDiff_deRhamDiff (p : ℕ) (ω : ⋀[A]^p (Omega K A)) :
    deRhamDiff K A (p + 1) (deRhamDiff K A p ω) = 0 :=
  Subtype.ext (exteriorDiff_exteriorDiff ω.1)

/-- Linear-map square-zero law `d^{p+1} ∘ₗ d^p = 0` for `deRhamDiff`. -/
@[simp]
theorem deRhamDiff_comp_deRhamDiff (p : ℕ) :
    (deRhamDiff K A (p + 1)).comp (deRhamDiff K A p) = 0 :=
  LinearMap.ext (deRhamDiff_deRhamDiff K A p)

/-- The **overconvergent de Rham cochain complex** `(Ω^•_{A/K}, d^•_{A/K})` in `ModuleCat K`. -/
noncomputable def deRhamComplex : CochainComplex (ModuleCat K) ℕ :=
  CochainComplex.of (fun p ↦ ModuleCat.of K (⋀[A]^p (Omega K A)))
    (fun p ↦ ModuleCat.ofHom (deRhamDiff K A p))
    (fun p ↦ ModuleCat.hom_ext (deRhamDiff_comp_deRhamDiff K A p))

/-- Definitional unfolding of `deRhamComplex K A` as `CochainComplex.of` over
`⋀[A]^p (Omega K A)` with differentials `deRhamDiff K A p`. -/
theorem deRhamComplex_def :
    deRhamComplex K A =
      CochainComplex.of (fun p ↦ ModuleCat.of K (⋀[A]^p (Omega K A)))
        (fun p ↦ ModuleCat.ofHom (deRhamDiff K A p))
        (fun p ↦ ModuleCat.hom_ext (deRhamDiff_comp_deRhamDiff K A p)) := by
  rfl

/-- Canonical isomorphism identifying `(deRhamComplex K A).X p` with `⋀[A]^p (Omega K A)`. -/
noncomputable def deRhamComplexXIso (p : ℕ) :
    (deRhamComplex K A).X p ≅ ModuleCat.of K (⋀[A]^p (Omega K A)) := by
  dsimp [deRhamComplex]; exact Iso.refl _

/-- Under `deRhamComplexXIso`, the cochain differential `(deRhamComplex K A).d p (p + 1)` is
`deRhamDiff K A p`. -/
@[reassoc]
theorem deRhamComplex_d (p : ℕ) :
    (deRhamComplex K A).d p (p + 1) ≫ (deRhamComplexXIso K A (p + 1)).hom =
      (deRhamComplexXIso K A p).hom ≫ ModuleCat.ofHom (deRhamDiff K A p) := by
  dsimp +instances [deRhamComplexXIso, deRhamComplex]; simp

/-- Elementwise evaluation of `(deRhamComplex K A).d p (p + 1)`. -/
theorem deRhamComplex_d_apply (p : ℕ) (x : (deRhamComplex K A).X p) :
    (deRhamComplex K A).d p (p + 1) x =
      (deRhamComplexXIso K A (p + 1)).inv
        (deRhamDiff K A p ((deRhamComplexXIso K A p).hom x)) := by
  rw [(Iso.eq_comp_inv _).mpr (deRhamComplex_d K A p), ModuleCat.comp_apply,
    ModuleCat.comp_apply, ConcreteCategory.hom_ofHom]

/-- Submodule `ker(d^p_{A/K})` of closed overconvergent `p`-forms. -/
noncomputable def closedForms (p : ℕ) : Submodule K (⋀[A]^p (Omega K A)) :=
  LinearMap.ker (deRhamDiff K A p)

/-- A `p`-form lies in `closedForms K A p` iff `deRhamDiff K A p ω = 0`. -/
@[simp, grind =]
theorem mem_closedForms {p : ℕ} (ω : ⋀[A]^p (Omega K A)) :
    ω ∈ closedForms K A p ↔ deRhamDiff K A p ω = 0 :=
  LinearMap.mem_ker

/-- Submodule of exact overconvergent `p`-forms (`⊥` at `p = 0`, `range(d^k_{A/K})` at `k + 1`). -/
noncomputable def exactForms : (p : ℕ) → Submodule K (⋀[A]^p (Omega K A))
  | 0 => ⊥
  | p + 1 => LinearMap.range (deRhamDiff K A p)

/-- In degree `0`, `exactForms K A 0` is `⊥`. -/
@[simp]
theorem exactForms_zero : exactForms K A 0 = ⊥ := by dsimp only [exactForms]

/-- In degree `p + 1`, `exactForms K A (p + 1)` is `LinearMap.range (deRhamDiff K A p)`. -/
@[simp]
theorem exactForms_succ (p : ℕ) :
    exactForms K A (p + 1) = LinearMap.range (deRhamDiff K A p) := by dsimp only [exactForms]

/-- Every exact overconvergent `p`-form is closed. -/
theorem exactForms_le_closedForms (p : ℕ) : exactForms K A p ≤ closedForms K A p := by
  cases p with
  | zero => simp
  | succ p => exact LinearMap.range_le_ker_iff.mpr (deRhamDiff_comp_deRhamDiff K A p)

/-- The `p`-th **overconvergent de Rham cohomology** `K`-vector space `H^p_dR(A/K)`. -/
abbrev deRhamCohomology (p : ℕ) : Type _ :=
  (deRhamComplex K A).homology p

private theorem deRhamComplex_d_inv_eq_zero_iff {p : ℕ} (ω : ⋀[A]^p (Omega K A)) :
    ω ∈ closedForms K A p ↔
      (deRhamComplex K A).d p (p + 1) ((deRhamComplexXIso K A p).inv ω) = 0 :=
  ((deRhamComplex K A).moduleCat_d_inv_eq_zero_iff (deRhamDiff K A)
    (deRhamComplex_d K A) ω).symm

private theorem mem_exactForms_iff_exists_d_eq_inv (p : ℕ) (ω : ⋀[A]^p (Omega K A)) :
    ω ∈ exactForms K A p ↔
      ∃ y : (deRhamComplex K A).X ((ComplexShape.up ℕ).prev p),
        (deRhamComplex K A).d ((ComplexShape.up ℕ).prev p) p y =
          (deRhamComplexXIso K A p).inv ω :=
  (deRhamComplex K A).moduleCat_mem_iff_exists_d_eq_inv (exactForms K A) (deRhamDiff K A)
    (deRhamComplex_d K A) rfl (fun _ ↦ rfl) p ω

namespace deRhamCohomology

/-- Canonical `K`-linear cohomology class map `closedForms K A p →ₗ[K] deRhamCohomology K A p`. -/
noncomputable def mk (p : ℕ) : closedForms K A p →ₗ[K] deRhamCohomology K A p :=
  (deRhamComplex K A).moduleCatCohomologyClassOfIso (fun k ↦ ⋀[A]^k (Omega K A)) (closedForms K A)
    (deRhamComplexXIso K A) (fun _ ω ↦ deRhamComplex_d_inv_eq_zero_iff K A ω) p

/-- Every overconvergent de Rham cohomology class is represented by a closed `p`-form. -/
theorem mk_surjective (p : ℕ) : Function.Surjective (mk K A p) :=
  (deRhamComplex K A).moduleCatCohomologyClassOfIso_surjective (fun k ↦ ⋀[A]^k (Omega K A))
    (closedForms K A) (deRhamComplexXIso K A)
    (fun _ ω ↦ deRhamComplex_d_inv_eq_zero_iff K A ω) p

/-- A closed `p`-form represents the zero cohomology class iff it is exact. -/
@[simp, grind =]
theorem mk_eq_zero_iff (p : ℕ) (ω : closedForms K A p) :
    mk K A p ω = 0 ↔ ω.1 ∈ exactForms K A p :=
  (deRhamComplex K A).moduleCatCohomologyClassOfIso_eq_zero_iff (fun k ↦ ⋀[A]^k (Omega K A))
    (closedForms K A) (exactForms K A) (deRhamComplexXIso K A)
    (fun _ η ↦ deRhamComplex_d_inv_eq_zero_iff K A η) (mem_exactForms_iff_exists_d_eq_inv K A) p ω

/-- Kernel of `deRhamCohomology.mk K A p` inside `closedForms K A p`. -/
theorem ker_mk (p : ℕ) :
    LinearMap.ker (mk K A p) = (exactForms K A p).comap (closedForms K A p).subtype :=
  Submodule.ext (mk_eq_zero_iff K A p)

/-- Canonical `K`-linear isomorphism `ker(d^p) / im(d^{p-1}) ≃ₗ[K] deRhamCohomology K A p`. -/
noncomputable def closedQuotExactEquiv (p : ℕ) :
    ((closedForms K A p) ⧸ (exactForms K A p).comap (closedForms K A p).subtype) ≃ₗ[K]
      deRhamCohomology K A p :=
  Submodule.quotEquivOfEq _ _ (ker_mk K A p).symm ≪≫ₗ
    (mk K A p).quotKerEquivOfSurjective (mk_surjective K A p)

/-- `closedQuotExactEquiv K A p` sends the quotient class of a closed `p`-form `ω` to
`mk K A p ω`. -/
@[simp]
theorem closedQuotExactEquiv_mkQ (p : ℕ) (ω : closedForms K A p) :
    closedQuotExactEquiv K A p (Submodule.Quotient.mk ω) = mk K A p ω :=
  (rfl)

end deRhamCohomology

end DeRhamComplex

section ExteriorDiffFunctoriality

variable {K A B C : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
  [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] [IsDaggerAlgebra K C]

/-- `exteriorMap f` intertwines `Omega.extDeriv K A` and `Omega.extDeriv K B`. -/
theorem exteriorMap_extDeriv (f : A →ₐ[K] B) (ω : Omega K A) :
    exteriorMap f (extDeriv K A ω) = extDeriv K B (mapSemilinear f ω) := by
  have hmem : ω ∈ Submodule.span A (Set.range (d K A)) := by rw [span_range_d]; trivial
  induction hmem using Submodule.span_induction with
  | mem _ hx => rcases hx with ⟨b, rfl⟩; rw [extDeriv_d, map_zero, mapSemilinear_d, extDeriv_d]
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
  | smul a η _ ih =>
    rw [extDeriv_smul, map_add, map_mul, exteriorMap_ι, exteriorMap_ι, mapSemilinear_d,
      exteriorMap_smul, ih, mapSemilinear_smul, extDeriv_smul]

/-- `exteriorMap f` commutes elementwise with `Omega.exteriorDiff`. -/
@[simp, grind =]
theorem exteriorMap_exteriorDiff (f : A →ₐ[K] B) (x : ExteriorAlgebra A (Omega K A)) :
    exteriorMap f (exteriorDiff K A x) = exteriorDiff K B (exteriorMap f x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap a =>
    rw [exteriorDiff_algebraMap, exteriorMap_ι, mapSemilinear_d, exteriorMap_algebraMap,
      exteriorDiff_algebraMap]
  | ι ω =>
    change exteriorMap f (exteriorDiff K A (ExteriorAlgebra.ι A ω)) =
      exteriorDiff K B (exteriorMap f (ExteriorAlgebra.ι A ω))
    rw [exteriorDiff_ι, exteriorMap_extDeriv, exteriorMap_ι, exteriorDiff_ι]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | mul x y hx hy =>
    rw [exteriorDiff_mul, map_add, map_mul, map_mul, hx, hy, exteriorMap_involute, map_mul,
      exteriorDiff_mul]

/-- Linear-map commutation `(exteriorMap f).toLinearMap ∘ₗ exteriorDiff K A =
exteriorDiff K B ∘ₗ (exteriorMap f).toLinearMap`. -/
theorem exteriorMap_comp_exteriorDiff (f : A →ₐ[K] B) :
    (exteriorMap f).toLinearMap.comp (exteriorDiff K A) =
      (exteriorDiff K B).comp (exteriorMap f).toLinearMap :=
  LinearMap.ext (exteriorMap_exteriorDiff f)

/-- `exteriorPowerMap f` intertwines `deRhamDiff K A p` and `deRhamDiff K B p`. -/
@[simp]
theorem exteriorPowerMap_comp_deRhamDiff (f : A →ₐ[K] B) (p : ℕ) :
    (exteriorPowerMap f (p + 1)).comp (deRhamDiff K A p) =
      (deRhamDiff K B p).comp (exteriorPowerMap f p) :=
  LinearMap.ext fun ω ↦ Subtype.ext <| by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_exteriorPowerMap_apply, coe_deRhamDiff,
      coe_deRhamDiff, coe_exteriorPowerMap_apply, exteriorMap_exteriorDiff]

/-- Pullback of closed overconvergent `p`-forms along `f : A →ₐ[K] B`. -/
noncomputable def closedFormsMap (f : A →ₐ[K] B) (p : ℕ) :
    closedForms K A p →ₗ[K] closedForms K B p :=
  (exteriorPowerMap f p).restrict fun ω hω ↦ by
    rw [mem_closedForms] at hω ⊢
    have hcomm := LinearMap.congr_fun (exteriorPowerMap_comp_deRhamDiff f p) ω
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hω, map_zero] at hcomm
    exact hcomm.symm

/-- Underlying `p`-form of `closedFormsMap f p ω` is `exteriorPowerMap f p ω.1`. -/
@[simp]
theorem coe_closedFormsMap_apply (f : A →ₐ[K] B) (p : ℕ) (ω : closedForms K A p) :
    (closedFormsMap f p ω : ⋀[B]^p (Omega K B)) = exteriorPowerMap f p ω.1 :=
  (rfl)

/-- Induced `K`-linear pullback `H^p_dR(A/K) →ₗ[K] H^p_dR(B/K)` on overconvergent de Rham
cohomology along `f : A →ₐ[K] B` (universe-polymorphic in `K`, `A`, `B`). -/
noncomputable def deRhamCohomologyMap (f : A →ₐ[K] B) (p : ℕ) :
    deRhamCohomology K A p →ₗ[K] deRhamCohomology K B p :=
  (Submodule.liftQ ((exactForms K A p).comap (closedForms K A p).subtype)
    ((deRhamCohomology.mk K B p).comp (closedFormsMap f p)) <| by
      intro ω hω
      rw [LinearMap.mem_ker, LinearMap.comp_apply, deRhamCohomology.mk_eq_zero_iff]
      cases p with
      | zero =>
        rw [Submodule.mem_comap, Submodule.subtype_apply, exactForms_zero, Submodule.mem_bot] at hω
        have h0 : ω = 0 := Subtype.ext hω
        rw [h0, map_zero]; exact zero_mem _
      | succ p =>
        rw [Submodule.mem_comap, Submodule.subtype_apply, exactForms_succ,
          LinearMap.mem_range] at hω
        obtain ⟨η, hη⟩ := hω
        rw [coe_closedFormsMap_apply, ← hη, ← LinearMap.comp_apply,
          exteriorPowerMap_comp_deRhamDiff]
        exact ⟨exteriorPowerMap f p η, rfl⟩).comp
    (deRhamCohomology.closedQuotExactEquiv K A p).symm.toLinearMap

/-- Action of `deRhamCohomologyMap f p` on the cohomology class of a closed `p`-form. -/
@[simp, grind =]
theorem deRhamCohomologyMap_mk (f : A →ₐ[K] B) (p : ℕ) (ω : closedForms K A p) :
    deRhamCohomologyMap f p (deRhamCohomology.mk K A p ω) =
      deRhamCohomology.mk K B p (closedFormsMap f p ω) := by
  have hsymm : (deRhamCohomology.closedQuotExactEquiv K A p).symm (deRhamCohomology.mk K A p ω) =
      Submodule.Quotient.mk ω := by
    apply (deRhamCohomology.closedQuotExactEquiv K A p).injective; simp
  dsimp only [deRhamCohomologyMap]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm, Submodule.liftQ_apply,
    LinearMap.comp_apply]

/-- `deRhamCohomologyMap` along `AlgHom.id K A` is the identity `K`-linear map. -/
@[simp]
theorem deRhamCohomologyMap_id (p : ℕ) :
    deRhamCohomologyMap (AlgHom.id K A) p = LinearMap.id := by
  ext c
  obtain ⟨ω, rfl⟩ := deRhamCohomology.mk_surjective K A p c
  have hid : closedFormsMap (AlgHom.id K A) p ω = ω := Subtype.ext (by simp)
  rw [deRhamCohomologyMap_mk, hid, LinearMap.id_apply]

/-- Functoriality `H^p(g ∘ f) = H^p(g) ∘ H^p(f)` of overconvergent de Rham cohomology. -/
@[simp]
theorem deRhamCohomologyMap_comp (g : B →ₐ[K] C) (f : A →ₐ[K] B) (p : ℕ) :
    deRhamCohomologyMap (g.comp f) p =
      (deRhamCohomologyMap g p).comp (deRhamCohomologyMap f p) := by
  ext c
  obtain ⟨ω, rfl⟩ := deRhamCohomology.mk_surjective K A p c
  have hcomp : closedFormsMap (g.comp f) p ω = closedFormsMap g p (closedFormsMap f p ω) :=
    Subtype.ext (by simp)
  rw [deRhamCohomologyMap_mk, hcomp, LinearMap.comp_apply, deRhamCohomologyMap_mk,
    deRhamCohomologyMap_mk]

/-- `K`-linear isomorphism `H^p_dR(A/K) ≃ₗ[K] H^p_dR(B/K)` induced by `e : A ≃ₐ[K] B`. -/
noncomputable def deRhamCohomologyCongr (e : A ≃ₐ[K] B) (p : ℕ) :
    deRhamCohomology K A p ≃ₗ[K] deRhamCohomology K B p :=
  LinearEquiv.ofLinearMap (deRhamCohomologyMap e.toAlgHom p)
    (deRhamCohomologyMap e.symm.toAlgHom p)
    (by rw [← deRhamCohomologyMap_comp, AlgEquiv.comp_symm, deRhamCohomologyMap_id])
    (by rw [← deRhamCohomologyMap_comp, AlgEquiv.symm_comp, deRhamCohomologyMap_id])

/-- Forward action of `deRhamCohomologyCongr e p` is `deRhamCohomologyMap e.toAlgHom p`. -/
@[simp, grind =]
theorem deRhamCohomologyCongr_apply (e : A ≃ₐ[K] B) (p : ℕ) (c : deRhamCohomology K A p) :
    deRhamCohomologyCongr e p c = deRhamCohomologyMap e.toAlgHom p c :=
  (rfl)

/-- Inverse action of `deRhamCohomologyCongr e p` is `deRhamCohomologyMap e.symm.toAlgHom p`. -/
@[simp, grind =]
theorem deRhamCohomologyCongr_symm_apply (e : A ≃ₐ[K] B) (p : ℕ) (c : deRhamCohomology K B p) :
    (deRhamCohomologyCongr e p).symm c = deRhamCohomologyMap e.symm.toAlgHom p c :=
  (rfl)

/-- `deRhamCohomologyCongr` along `AlgEquiv.refl` is the identity `K`-linear equivalence. -/
@[simp]
theorem deRhamCohomologyCongr_refl (p : ℕ) :
    deRhamCohomologyCongr (AlgEquiv.refl (R := K) (A₁ := A)) p = LinearEquiv.refl K _ := by
  ext c
  simp

/-- The inverse of `deRhamCohomologyCongr e p` is `deRhamCohomologyCongr e.symm p`. -/
theorem deRhamCohomologyCongr_symm (e : A ≃ₐ[K] B) (p : ℕ) :
    (deRhamCohomologyCongr e p).symm = deRhamCohomologyCongr e.symm p := by
  ext c
  rfl

/-- Functoriality of `deRhamCohomologyCongr` under composition of `K`-algebra equivalences. -/
@[simp]
theorem deRhamCohomologyCongr_trans (e₁ : A ≃ₐ[K] B) (e₂ : B ≃ₐ[K] C) (p : ℕ) :
    deRhamCohomologyCongr (e₁.trans e₂) p =
      (deRhamCohomologyCongr e₁ p).trans (deRhamCohomologyCongr e₂ p) := by
  ext c
  change deRhamCohomologyMap (e₂.toAlgHom.comp e₁.toAlgHom) p c = _
  simp

end ExteriorDiffFunctoriality

section CochainMapSameUniverse

universe u v
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : Type v} [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]
  [IsDaggerAlgebra K A] [IsDaggerAlgebra K B] [IsDaggerAlgebra K C]

/-- Categorical cochain map `deRhamComplex K A ⟶ deRhamComplex K B` in `ModuleCat K` induced by
`f : A →ₐ[K] B` (when `A` and `B` share a universe). -/
noncomputable def deRhamComplexMap (f : A →ₐ[K] B) :
    deRhamComplex K A ⟶ deRhamComplex K B where
  f p := (deRhamComplexXIso K A p).hom ≫
    ModuleCat.ofHom (exteriorPowerMap f p) ≫ (deRhamComplexXIso K B p).inv
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    refine (cancel_mono (deRhamComplexXIso K B (p + 1)).hom).mp ?_
    simp only [Category.assoc, deRhamComplex_d, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id, deRhamComplex_d_assoc, ← ModuleCat.ofHom_comp,
      exteriorPowerMap_comp_deRhamDiff]

/-- Under `deRhamComplexXIso`, the degree-`p` component of `deRhamComplexMap f` is
`exteriorPowerMap f p`. -/
@[simp]
theorem deRhamComplexMap_f_hom (f : A →ₐ[K] B) (p : ℕ) :
    (deRhamComplexMap f).f p ≫ (deRhamComplexXIso K B p).hom =
      (deRhamComplexXIso K A p).hom ≫ ModuleCat.ofHom (exteriorPowerMap f p) := by
  simp [deRhamComplexMap]

/-- `deRhamComplexMap` along `AlgHom.id K A` is the identity cochain map. -/
@[simp]
theorem deRhamComplexMap_id :
    deRhamComplexMap (AlgHom.id K A) = 𝟙 (deRhamComplex K A) := by
  ext p : 2; simp [deRhamComplexMap]

/-- Functoriality of `deRhamComplexMap` under composition. -/
@[simp]
theorem deRhamComplexMap_comp (g : B →ₐ[K] C) (f : A →ₐ[K] B) :
    deRhamComplexMap (g.comp f) = deRhamComplexMap f ≫ deRhamComplexMap g := by
  ext p : 2; simp [deRhamComplexMap, ModuleCat.ofHom_comp]

/-- Categorical `HomologicalComplex.homologyMap` of `deRhamComplexMap f` agrees with
`deRhamCohomologyMap f p`. -/
theorem homologyMap_deRhamComplexMap_eq (f : A →ₐ[K] B) (p : ℕ) :
    (HomologicalComplex.homologyMap (deRhamComplexMap f) p).hom = deRhamCohomologyMap f p := by
  ext c
  obtain ⟨ω, rfl⟩ := deRhamCohomology.mk_surjective K A p c
  rw [deRhamCohomologyMap_mk]
  let zA : (deRhamComplex K A).cycles p :=
    (deRhamComplex K A).moduleCatCyclesMk ((deRhamComplexXIso K A p).inv ω.1) (p + 1)
      (CochainComplex.next ℕ p) ((deRhamComplex_d_inv_eq_zero_iff K A ω.1).mp ω.2)
  have hzA : deRhamCohomology.mk K A p ω = (deRhamComplex K A).homologyπ p zA :=
    (deRhamComplex K A).moduleCatCohomologyClassOfIso_apply (fun k ↦ ⋀[A]^k (Omega K A))
      (closedForms K A) (deRhamComplexXIso K A)
      (fun _ η ↦ deRhamComplex_d_inv_eq_zero_iff K A η) p ω
  have himg : (deRhamComplexXIso K B p).hom
      ((deRhamComplex K B).iCycles p (HomologicalComplex.cyclesMap (deRhamComplexMap f) p zA)) =
      (closedFormsMap f p ω).1 := by
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk, ← ModuleCat.comp_apply,
      deRhamComplexMap_f_hom, ModuleCat.comp_apply, Iso.inv_hom_id_apply,
      ConcreteCategory.hom_ofHom, coe_closedFormsMap_apply]
  rw [hzA, ModuleCat.Hom.hom, HomologicalComplex.moduleCat_homologyMap_homologyπ]
  exact ((deRhamComplex K B).moduleCatCohomologyClassOfIso_eq_homologyπ
    (fun k ↦ ⋀[B]^k (Omega K B)) (closedForms K B) (deRhamComplexXIso K B)
    (fun _ η ↦ deRhamComplex_d_inv_eq_zero_iff K B η) (closedFormsMap f p ω)
    (HomologicalComplex.cyclesMap (deRhamComplexMap f) p zA) himg).symm

end CochainMapSameUniverse

section Vanishing

variable (K A : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A] [IsDaggerAlgebra K A]

/-- `Omega K A` is spanned over `A` by the `presentationDim K A` coordinate differentials
`d K A (presentation K A (X i))`. -/
theorem span_range_d_presentation_X :
    Submodule.span A (Set.range fun i : Fin (presentationDim K A) ↦
      d K A (presentation K A (washnitzerAlgebra.X (Fin (presentationDim K A)) K i))) = ⊤ := by
  rw [eq_top_iff, ← span_range_d K A, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  obtain ⟨w, rfl⟩ := presentation_surjective K A a
  rw [← mapSemilinear_d (presentation K A) w, d_eq_sum, map_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [mapSemilinear_smul, mapSemilinear_d]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Vanishing of differential forms above presentation dimension**: if `presentationDim K A < p`,
then `⋀[A]^p (Omega K A)` is a subsingleton. -/
theorem subsingleton_exteriorPower_of_presentationDim_lt {p : ℕ}
    (hp : presentationDim K A < p) : Subsingleton (⋀[A]^p (Omega K A)) :=
  exteriorPower.subsingleton_of_span_eq_top_of_card_lt _ (span_range_d_presentation_X K A) p
    (by simpa using hp)

/-- **Vanishing of overconvergent de Rham cohomology above presentation dimension**: if
`presentationDim K A < p`, then `deRhamCohomology K A p` is a subsingleton. -/
theorem subsingleton_deRhamCohomology_of_presentationDim_lt {p : ℕ}
    (hp : presentationDim K A < p) : Subsingleton (deRhamCohomology K A p) := by
  have : Subsingleton (⋀[A]^p (Omega K A)) :=
    subsingleton_exteriorPower_of_presentationDim_lt K A hp
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨ω, rfl⟩ := deRhamCohomology.mk_surjective K A p c
  have hω : ω = 0 := Subtype.ext (Subsingleton.elim ω.1 0)
  rw [hω, map_zero]

end Vanishing

/-! ### 2. Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

variable (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "W₀" => washnitzerAlgebra (Fin 0) K
local notation "W₂" => washnitzerAlgebra (Fin 2) K

omit [CompleteSpace K] in
private theorem presentationDim_washnitzerFinZero : presentationDim K W₀ = 0 :=
  Nat.le_zero.mp (presentationDim_le (AlgHom.id K W₀) Function.surjective_id)

/-- On `W₀ = K⟨∅⟩† ≅ K`, every positive exterior power `⋀[W₀]^(p + 1) (Omega K W₀)` vanishes. -/
instance instSubsingletonExteriorPowerWashnitzerEmptySucc (p : ℕ) :
    Subsingleton (⋀[W₀]^(p + 1) (Omega K W₀)) :=
  subsingleton_exteriorPower_of_presentationDim_lt K W₀
    (by rw [presentationDim_washnitzerFinZero]; exact Nat.succ_pos p)

/-- On `W₀ = K⟨∅⟩† ≅ K`, `deRhamCohomology K W₀ (p + 1)` vanishes for every `p : ℕ`. -/
instance instSubsingletonDeRhamCohomologyWashnitzerEmptySucc (p : ℕ) :
    Subsingleton (deRhamCohomology K W₀ (p + 1)) :=
  subsingleton_deRhamCohomology_of_presentationDim_lt K W₀
    (by rw [presentationDim_washnitzerFinZero]; exact Nat.succ_pos p)

/-- Canonical `K`-linear isomorphism `deRhamCohomology K W₀ 0 ≃ₗ[K] K` on `W₀ = K⟨∅⟩†`. -/
noncomputable def deRhamCohomologyZeroWashnitzerEmptyEquiv : deRhamCohomology K W₀ 0 ≃ₗ[K] K := by
  have hclosed : closedForms K W₀ 0 = ⊤ := eq_top_iff.mpr fun ω _ ↦ Subsingleton.elim _ 0
  let eZ : (⋀[W₀]^0 (Omega K W₀)) ≃ₗ[K] closedForms K W₀ 0 :=
    (LinearEquiv.ofTop (closedForms K W₀ 0) hclosed).symm
  have hinj : Function.Injective ((deRhamCohomology.mk K W₀ 0).comp eZ.toLinearMap) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, deRhamCohomology.mk_eq_zero_iff,
      exactForms_zero, Submodule.mem_bot] at hx
    exact eZ.map_eq_zero_iff.mp (Subtype.ext hx)
  have hsurj : Function.Surjective ((deRhamCohomology.mk K W₀ 0).comp eZ.toLinearMap) :=
    (deRhamCohomology.mk_surjective K W₀ 0).comp eZ.surjective
  exact (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).symm.trans <|
    ((exteriorPower.zeroEquiv W₀ (Omega K W₀)).restrictScalars K).trans
      (washnitzerAlgebra.isEmptyAlgEquiv (Fin 0) K).toLinearEquiv

/-- `(deRhamCohomologyZeroWashnitzerEmptyEquiv K).symm` sends `c : K` to the cohomology class of
the constant `0`-form corresponding to `algebraMap K W₀ c`. -/
@[simp]
theorem deRhamCohomologyZeroWashnitzerEmptyEquiv_symm_apply (c : K) :
    (deRhamCohomologyZeroWashnitzerEmptyEquiv K).symm c =
      deRhamCohomology.mk K W₀ 0
        ⟨(exteriorPower.zeroEquiv W₀ (Omega K W₀)).symm (algebraMap K W₀ c),
          (mem_closedForms K W₀ _).mpr (Subsingleton.elim _ 0)⟩ := by
  have hconst : (washnitzerAlgebra.isEmptyAlgEquiv (Fin 0) K).symm c = algebraMap K W₀ c := by
    simpa using (washnitzerAlgebra.isEmptyAlgEquiv (Fin 0) K).symm.commutes c
  have hdef : (deRhamCohomologyZeroWashnitzerEmptyEquiv K).symm c =
      deRhamCohomology.mk K W₀ 0
        ⟨(exteriorPower.zeroEquiv W₀ (Omega K W₀)).symm
          ((washnitzerAlgebra.isEmptyAlgEquiv (Fin 0) K).symm c),
          (mem_closedForms K W₀ _).mpr (Subsingleton.elim _ 0)⟩ := rfl
  rw [hdef]
  congr 1
  exact Subtype.ext (congrArg (exteriorPower.zeroEquiv W₀ (Omega K W₀)).symm hconst)

/-- `deRhamCohomologyZeroWashnitzerEmptyEquiv K` evaluates the cohomology class of a closed
`0`-form via `exteriorPower.zeroEquiv` and `washnitzerAlgebra.isEmptyAlgEquiv`. -/
@[simp]
theorem deRhamCohomologyZeroWashnitzerEmptyEquiv_mk (ω : closedForms K W₀ 0) :
    deRhamCohomologyZeroWashnitzerEmptyEquiv K (deRhamCohomology.mk K W₀ 0 ω) =
      washnitzerAlgebra.isEmptyAlgEquiv (Fin 0) K
        (exteriorPower.zeroEquiv W₀ (Omega K W₀) ω.1) := by
  apply (deRhamCohomologyZeroWashnitzerEmptyEquiv K).symm.injective
  rw [LinearEquiv.symm_apply_apply, deRhamCohomologyZeroWashnitzerEmptyEquiv_symm_apply]
  congr 1
  apply Subtype.ext
  have hconst : algebraMap K W₀
      (washnitzerAlgebra.isEmptyAlgEquiv (Fin 0) K
        (exteriorPower.zeroEquiv W₀ (Omega K W₀) ω.1)) =
      exteriorPower.zeroEquiv W₀ (Omega K W₀) ω.1 := by
    simpa [← (washnitzerAlgebra.isEmptyAlgEquiv (Fin 0) K).symm.commutes] using
      (washnitzerAlgebra.isEmptyAlgEquiv (Fin 0) K).symm_apply_apply
        (exteriorPower.zeroEquiv W₀ (Omega K W₀) ω.1)
  rw [hconst, LinearEquiv.symm_apply_apply]

/-- `deRhamCohomology K W₀ 0` is nontrivial over every complete ultrametric normed field `K`. -/
instance instNontrivialDeRhamCohomologyZeroWashnitzerEmpty :
    Nontrivial (deRhamCohomology K W₀ 0) :=
  (deRhamCohomologyZeroWashnitzerEmptyEquiv K).toEquiv.nontrivial

/-- On `W₂ = K⟨X₀, X₁⟩†`, `d X₀ ∧ d X₁` is nonzero in `ExteriorAlgebra W₂ (Omega K W₂)`. -/
theorem wedge_d_X_zero_one_ne_zero :
    ExteriorAlgebra.ι W₂ (d K W₂ (washnitzerAlgebra.X (Fin 2) K 0)) *
      ExteriorAlgebra.ι W₂ (d K W₂ (washnitzerAlgebra.X (Fin 2) K 1)) ≠ 0 := by
  have h01 : (0 : Fin 2) < 1 := by decide
  rw [← washnitzerBasis_apply, ← washnitzerBasis_apply,
    ← TauCeti.ExteriorAlgebra.basis_pair (washnitzerBasis (Fin 2) K) h01]
  intro h0
  have hrepr := congrArg (fun x ↦ (washnitzerBasis (Fin 2) K).ExteriorAlgebra.repr x {0, 1}) h0
  rw [Module.Basis.repr_self, Finsupp.single_eq_same, map_zero, Finsupp.zero_apply] at hrepr
  exact one_ne_zero hrepr

/-- On `W₂ = K⟨X₀, X₁⟩†`, `deRhamDiff K W₂ 1` sends `X₀ • d X₁` to the nonzero `2`-form
`d X₀ ∧ d X₁`. -/
theorem deRhamDiff_one_washnitzerFinTwo_ne_zero :
    deRhamDiff K W₂ 1
      ⟨ExteriorAlgebra.ι W₂
          (washnitzerAlgebra.X (Fin 2) K 0 • d K W₂ (washnitzerAlgebra.X (Fin 2) K 1)),
        TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _⟩ ≠ 0 := by
  intro h0
  have hval := congrArg Subtype.val h0
  rw [coe_deRhamDiff, exteriorDiff_ι, extDeriv_smul_d, Submodule.coe_zero] at hval
  exact wedge_d_X_zero_one_ne_zero K hval

/-- `⋀[W₂]^2 (Omega K W₂)` is nontrivial. -/
instance instNontrivialExteriorPowerTwoWashnitzerFinTwo :
    Nontrivial (⋀[W₂]^2 (Omega K W₂)) :=
  ⟨⟨_, 0, deRhamDiff_one_washnitzerFinTwo_ne_zero K⟩⟩

/-- On `W₂ = K⟨X₀, X₁⟩†`, `⋀[W₂]^3 (Omega K W₂)` is a subsingleton. -/
instance instSubsingletonExteriorPowerThreeWashnitzerFinTwo :
    Subsingleton (⋀[W₂]^3 (Omega K W₂)) := by
  have hp : presentationDim K W₂ ≤ 2 :=
    presentationDim_le (AlgHom.id K W₂) Function.surjective_id
  exact subsingleton_exteriorPower_of_presentationDim_lt K W₂ (Nat.lt_succ_of_le hp)

end Witnesses

end TauCeti.Dagger.Omega
