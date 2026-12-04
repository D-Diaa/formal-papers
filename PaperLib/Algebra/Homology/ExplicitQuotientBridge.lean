module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Explicit Quotient Module Bridges for `ModuleCat` Chain and Cochain Complexes

This module connects categorical homology and cohomology `(C.homology q)` of $\mathbb{N}$-indexed
chain and cochain complexes in `ModuleCat R` (over an arbitrary ring `R`) to concrete
$\ker / \mathrm{im}$ quotient $R$-modules `HomologicalComplex.ChainHomology` and
`HomologicalComplex.CochainHomology`, together with naturality under chain and cochain morphisms.

## Main declarations

- `HomologicalComplex.chainCycles`, `HomologicalComplex.chainBoundaries`,
  `HomologicalComplex.ChainHomology`, `HomologicalComplex.chainHomologyZeroEquiv`,
  `HomologicalComplex.chainHomologyMap`: explicit cycle submodules, boundary submodules, quotient
  homology $R$-modules, degree-$0$ cokernel equivalence, and induced homology linear maps.
- `HomologicalComplex.chainComplexHomologyEquiv`,
  `HomologicalComplex.chainComplexHomologyEquiv_naturality`: natural $R$-linear isomorphism between
  `↥(C.homology q)` for `C : ChainComplex (ModuleCat R) ℕ` and `ChainHomology`.
- `HomologicalComplex.cochainCocycles`, `HomologicalComplex.cochainCoboundaries`,
  `HomologicalComplex.CochainHomology`, `HomologicalComplex.cochainHomologyZeroEquiv`,
  `HomologicalComplex.cochainHomologyMap`: explicit cocycle submodules, coboundary submodules,
  quotient cohomology $R$-modules, degree-$0$ kernel equivalence, and induced cohomology linear
  maps.
- `HomologicalComplex.cochainComplexHomologyEquiv`,
  `HomologicalComplex.cochainComplexHomologyEquiv_naturality`: natural $R$-linear isomorphism
  between `↥(C.homology q)` for `C : CochainComplex (ModuleCat R) ℕ` and `CochainHomology`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  §1.1–1.2.
-/

public section

namespace HomologicalComplex

open CategoryTheory

universe v u

variable {R : Type u} [Ring R]

/-- Degree-$q$ cycle submodule $Z_q(M, d) \le M_q$ of an $\mathbb{N}$-indexed chain complex:
$Z_0(M, d) = \top$ and $Z_{q+1}(M, d) = \ker(d_q)$. -/
@[expose]
def chainCycles {M : ℕ → Type v} [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    (d : ∀ q, M (q + 1) →ₗ[R] M q) : ∀ q : ℕ, Submodule R (M q)
  | 0 => ⊤
  | q + 1 => LinearMap.ker (d q)

/-- Every degree-$0$ element is a cycle of `HomologicalComplex.chainCycles`. -/
@[simp] theorem mem_chainCycles_zero {M : ℕ → Type v} [∀ q, AddCommGroup (M q)]
    [∀ q, Module R (M q)] (d : ∀ q, M (q + 1) →ₗ[R] M q) (x : M 0) :
    x ∈ chainCycles d 0 := trivial

/-- Positive-degree cycle membership in `HomologicalComplex.chainCycles`. -/
@[simp, grind =] theorem mem_chainCycles_succ {M : ℕ → Type v} [∀ q, AddCommGroup (M q)]
    [∀ q, Module R (M q)] (d : ∀ q, M (q + 1) →ₗ[R] M q) (q : ℕ) (x : M (q + 1)) :
    x ∈ chainCycles d (q + 1) ↔ d q x = 0 := LinearMap.mem_ker

/-- Boundary submodule $B_q(M, d) \le Z_q(M, d)$ obtained by pulling back $\mathrm{im}(d_q)$
along the cycle inclusion $Z_q(M, d) \hookrightarrow M_q$. -/
@[expose]
def chainBoundaries {M : ℕ → Type v} [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    (d : ∀ q, M (q + 1) →ₗ[R] M q) (q : ℕ) : Submodule R (chainCycles d q) :=
  (LinearMap.range (d q)).comap (chainCycles d q).subtype

/-- Membership characterization for `HomologicalComplex.chainBoundaries`. -/
@[simp, grind =] theorem mem_chainBoundaries_iff {M : ℕ → Type v} [∀ q, AddCommGroup (M q)]
    [∀ q, Module R (M q)] (d : ∀ q, M (q + 1) →ₗ[R] M q) (q : ℕ) (z : chainCycles d q) :
    z ∈ chainBoundaries d q ↔ (z : M q) ∈ LinearMap.range (d q) := Iff.rfl

/-- Concrete degree-$q$ chain homology module $Z_q(M, d) / B_q(M, d)$. -/
abbrev ChainHomology {M : ℕ → Type v} [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    (d : ∀ q, M (q + 1) →ₗ[R] M q) (q : ℕ) : Type v :=
  ↥(chainCycles d q) ⧸ chainBoundaries d q

/-- Canonical $R$-linear isomorphism `ChainHomology d 0 ≃ₗ[R] M 0 ⧸ LinearMap.range (d 0)`. -/
def chainHomologyZeroEquiv {M : ℕ → Type v} [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    (d : ∀ q, M (q + 1) →ₗ[R] M q) :
    ChainHomology d 0 ≃ₗ[R] (M 0 ⧸ LinearMap.range (d 0)) where
  toFun := Submodule.liftQ (chainBoundaries d 0)
    ((LinearMap.range (d 0)).mkQ.comp (chainCycles d 0).subtype)
    (fun _ hz ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hz)
  invFun := Submodule.liftQ (LinearMap.range (d 0))
    ((chainBoundaries d 0).mkQ.comp
      ((LinearMap.id : M 0 →ₗ[R] M 0).codRestrict (chainCycles d 0) fun _ ↦ trivial))
    (fun _ hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hx)
  left_inv q := by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨_, _⟩, rfl⟩
    rfl
  right_inv q := by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨_, rfl⟩
    rfl
  map_add' := map_add _
  map_smul' := map_smul _

/-- Induced $R$-linear map on `HomologicalComplex.ChainHomology` from a chain map $f_q \circ d_M(q)
= d_N(q) \circ f_{q+1}$. -/
@[expose]
def chainHomologyMap {M N : ℕ → Type v}
    [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    [∀ q, AddCommGroup (N q)] [∀ q, Module R (N q)]
    (dM : ∀ q, M (q + 1) →ₗ[R] M q) (dN : ∀ q, N (q + 1) →ₗ[R] N q)
    (f : ∀ q, M q →ₗ[R] N q)
    (hcomm : ∀ q, (f q).comp (dM q) = (dN q).comp (f (q + 1))) (q : ℕ) :
    ChainHomology dM q →ₗ[R] ChainHomology dN q :=
  Submodule.mapQ (chainBoundaries dM q) (chainBoundaries dN q)
    ((f q).restrict (p := chainCycles dM q) (q := chainCycles dN q) (by
      cases q with
      | zero => intro _ _; trivial
      | succ r =>
        intro x hx
        rw [mem_chainCycles_succ] at hx ⊢
        have hc := LinearMap.congr_fun (hcomm r) x
        simp only [LinearMap.comp_apply] at hc
        rw [← hc, hx, map_zero]))
    (by
      rintro ⟨_, _⟩ ⟨y, rfl⟩
      refine ⟨f (q + 1) y, ?_⟩
      simpa using (LinearMap.congr_fun (hcomm q) y).symm)

/-- Evaluation of `HomologicalComplex.chainHomologyMap` on a cycle class. -/
@[simp] theorem chainHomologyMap_mk {M N : ℕ → Type v}
    [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    [∀ q, AddCommGroup (N q)] [∀ q, Module R (N q)]
    (dM : ∀ q, M (q + 1) →ₗ[R] M q) (dN : ∀ q, N (q + 1) →ₗ[R] N q)
    (f : ∀ q, M q →ₗ[R] N q)
    (hcomm : ∀ q, (f q).comp (dM q) = (dN q).comp (f (q + 1))) (q : ℕ)
    (x : M q) (hx : x ∈ chainCycles dM q) :
    chainHomologyMap dM dN f hcomm q (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨f q x, by
        cases q with
        | zero => trivial
        | succ r =>
          rw [mem_chainCycles_succ] at hx ⊢
          have hc := LinearMap.congr_fun (hcomm r) x
          simp only [LinearMap.comp_apply] at hc
          rw [← hc, hx, map_zero]⟩ := rfl

private noncomputable def chainComplexQuotZero (C : ChainComplex (ModuleCat.{v} R) ℕ) :
    ↥((C.sc' 1 0 0).moduleCatLeftHomologyData.H) ≃ₗ[R]
      ChainHomology (M := fun n ↦ ↥(C.X n)) (fun n ↦ (C.d (n + 1) n).hom) 0 :=
  Submodule.Quotient.equiv _ _
    (LinearEquiv.ofEq _ _ (by
      have hd : C.d 0 0 = 0 := C.shape 0 0 (by simp)
      dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
      rw [hd, ModuleCat.hom_zero, LinearMap.ker_zero]; rfl))
    (by
      have hker : LinearMap.ker (C.sc' 1 0 0).g.hom = ⊤ := by
        have hd : C.d 0 0 = 0 := C.shape 0 0 (by simp)
        dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
        rw [hd, ModuleCat.hom_zero, LinearMap.ker_zero]
      ext ⟨x, hx⟩
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨⟨x', _⟩, ⟨y, hy⟩, heq⟩
        have hxx' : x' = x := congr_arg Subtype.val heq
        subst hxx'
        exact ⟨y, congr_arg Subtype.val hy⟩
      · rintro ⟨y, hy⟩
        exact ⟨⟨x, hker.symm ▸ trivial⟩, ⟨y, Subtype.ext hy⟩, Subtype.ext rfl⟩)

private noncomputable def chainComplexQuotSucc (C : ChainComplex (ModuleCat.{v} R) ℕ) (r : ℕ) :
    ↥((C.sc' (r + 2) (r + 1) r).moduleCatLeftHomologyData.H) ≃ₗ[R]
      ChainHomology (M := fun n ↦ ↥(C.X n)) (fun n ↦ (C.d (n + 1) n).hom) (r + 1) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.refl R _) (by
    ext ⟨x, hx⟩
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨⟨x', _⟩, ⟨y, hy⟩, heq⟩
      have hxx' : x' = x := congr_arg Subtype.val heq
      subst hxx'
      exact ⟨y, congr_arg Subtype.val hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨⟨x, hx⟩, ⟨y, Subtype.ext hy⟩, rfl⟩)

/-- Explicit $R$-linear equivalence between categorical homology `(C.homology q)` of a
`ChainComplex (ModuleCat R) ℕ` and `HomologicalComplex.ChainHomology`. -/
noncomputable def chainComplexHomologyEquiv (C : ChainComplex (ModuleCat.{v} R) ℕ) :
    (q : ℕ) → ↥(C.homology q) ≃ₗ[R]
      ChainHomology (M := fun n ↦ ↥(C.X n)) (fun n ↦ (C.d (n + 1) n).hom) q
  | 0 =>
    ((C.homologyIsoSc' 1 0 0 (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero) ≪≫
        (C.sc' 1 0 0).moduleCatHomologyIso).toLinearEquiv.trans (chainComplexQuotZero C)
  | r + 1 =>
    ((C.homologyIsoSc' (r + 2) (r + 1) r (ChainComplex.prev ℕ (r + 1))
      (ChainComplex.next_nat_succ r)) ≪≫
        (C.sc' (r + 2) (r + 1) r).moduleCatHomologyIso).toLinearEquiv.trans
      (chainComplexQuotSucc C r)

private lemma shortComplex_homologyMap_mkQ {S T : ShortComplex (ModuleCat.{v} R)} (ψ : S ⟶ T)
    (v : LinearMap.ker S.g.hom) :
    T.moduleCatHomologyIso.hom
        (ShortComplex.homologyMap ψ (S.moduleCatHomologyIso.inv (Submodule.Quotient.mk v))) =
      Submodule.Quotient.mk ⟨ψ.τ₂.hom v.1, by
        have h := ConcreteCategory.congr_hom ψ.comm₂₃ v.1
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
        rw [LinearMap.mem_ker, h, LinearMap.mem_ker.mp v.2, map_zero]⟩ := by
  let v' : S.moduleCatLeftHomologyData.K := v
  change T.moduleCatHomologyIso.hom (ShortComplex.homologyMap ψ
      (S.moduleCatHomologyIso.inv (Submodule.Quotient.mk v'))) = _
  rw [(ShortComplex.moduleCatCyclesIso_inv_π_apply S v').symm]
  have h2 := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality ψ)
    (S.moduleCatCyclesIso.inv v')
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  rw [h2, ShortComplex.π_moduleCatCyclesIso_hom_apply]
  change Submodule.Quotient.mk
      (T.moduleCatCyclesIso.hom (ShortComplex.cyclesMap ψ (S.moduleCatCyclesIso.inv v'))) = _
  congr 1
  apply Subtype.ext
  change (T.moduleCatCyclesIso.hom ≫ T.moduleCatLeftHomologyData.i)
      (ShortComplex.cyclesMap ψ (S.moduleCatCyclesIso.inv v')) = _
  rw [ShortComplex.moduleCatCyclesIso_hom_i]
  have hc := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i ψ) (S.moduleCatCyclesIso.inv v')
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  exact hc.trans (congrArg ψ.τ₂.hom (ShortComplex.moduleCatCyclesIso_inv_iCycles_apply S v'))

private lemma homologyMap_isoSc'_natural {ι : Type*} {c : ComplexShape ι}
    {C D : HomologicalComplex (ModuleCat.{v} R) c} (f : C ⟶ D) {i j k : ι}
    (hi : c.prev j = i) (hk : c.next j = k) (x : ↥(C.homology j)) :
    (D.homologyIsoSc' i j k hi hk).hom ((HomologicalComplex.homologyMap f j) x) =
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' _ c i j k).map f)
        ((C.homologyIsoSc' i j k hi hk).hom x) := by
  have hiso : HomologicalComplex.homologyMap f j ≫ (D.homologyIsoSc' i j k hi hk).hom =
      (C.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' _ c i j k).map f) := by
    change ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ c j).map f) ≫
        ShortComplex.homologyMap ((HomologicalComplex.natIsoSc' _ c i j k hi hk).hom.app D) =
      ShortComplex.homologyMap ((HomologicalComplex.natIsoSc' _ c i j k hi hk).hom.app C) ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' _ c i j k).map f)
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    exact (HomologicalComplex.natIsoSc' (ModuleCat.{v} R) c i j k hi hk).hom.naturality f
  exact ConcreteCategory.congr_hom hiso x

/-- Naturality of `HomologicalComplex.chainComplexHomologyEquiv` with respect to chain complex
morphisms $f : C \to D$. -/
theorem chainComplexHomologyEquiv_naturality {C D : ChainComplex (ModuleCat.{v} R) ℕ}
    (f : C ⟶ D) (q : ℕ) (x : ↥(C.homology q)) :
    chainComplexHomologyEquiv D q ((HomologicalComplex.homologyMap f q) x) =
      chainHomologyMap (M := fun n ↦ ↥(C.X n)) (N := fun n ↦ ↥(D.X n))
        (fun n ↦ (C.d (n + 1) n).hom) (fun n ↦ (D.d (n + 1) n).hom)
        (fun n ↦ (f.f n).hom)
        (fun n ↦ by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, f.comm])
        q (chainComplexHomologyEquiv C q x) := by
  cases q with
  | zero =>
    have hprev := ChainComplex.prev ℕ 0
    have hnext := ChainComplex.next_nat_zero
    let ψ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{v} R)
      (ComplexShape.down ℕ) 1 0 0).map f
    let y : ↥(LinearMap.ker (C.sc' 1 0 0).g.hom) ⧸ (C.sc' 1 0 0).moduleCatToCycles.range :=
      (C.sc' 1 0 0).moduleCatHomologyIso.hom ((C.homologyIsoSc' 1 0 0 hprev hnext).hom x)
    obtain ⟨⟨z, hz'⟩, hy⟩ := Submodule.Quotient.mk_surjective _ y
    have hnat1 := homologyMap_isoSc'_natural (i := 1) f hprev hnext x
    have hsc := shortComplex_homologyMap_mkQ ψ ⟨z, hz'⟩
    have hx_inv : (C.homologyIsoSc' 1 0 0 hprev hnext).hom x =
        (C.sc' 1 0 0).moduleCatHomologyIso.inv (Submodule.Quotient.mk ⟨z, hz'⟩) := by
      have hy' : Submodule.Quotient.mk ⟨z, hz'⟩ =
          (C.sc' 1 0 0).moduleCatHomologyIso.hom
            ((C.homologyIsoSc' 1 0 0 hprev hnext).hom x) := hy
      rw [hy']
      exact (ConcreteCategory.congr_hom (C.sc' 1 0 0).moduleCatHomologyIso.hom_inv_id
        ((C.homologyIsoSc' 1 0 0 hprev hnext).hom x)).symm
    let z₀ : ↥(C.X 0) := z
    have hz0 : z₀ ∈ chainCycles (M := fun n ↦ ↥(C.X n)) (fun n ↦ (C.d (n + 1) n).hom) 0 :=
      mem_chainCycles_zero (M := fun n ↦ ↥(C.X n)) (fun n ↦ (C.d (n + 1) n).hom) z₀
    have hC : chainComplexHomologyEquiv C 0 x = Submodule.Quotient.mk ⟨z₀, hz0⟩ := by
      change chainComplexQuotZero C y = _
      rw [← hy]
      rfl
    have hD : chainComplexHomologyEquiv D 0 ((HomologicalComplex.homologyMap f 0) x) =
        Submodule.Quotient.mk ⟨(f.f 0).hom z₀,
          mem_chainCycles_zero (M := fun n ↦ ↥(D.X n)) (fun n ↦ (D.d (n + 1) n).hom) _⟩ := by
      change chainComplexQuotZero D ((D.sc' 1 0 0).moduleCatHomologyIso.hom
          ((D.homologyIsoSc' 1 0 0 hprev hnext).hom
            ((HomologicalComplex.homologyMap f 0) x))) = _
      rw [hnat1, hx_inv, hsc]
      rfl
    rw [hC, hD, chainHomologyMap_mk]
  | succ r =>
    have hprev := ChainComplex.prev ℕ (r + 1)
    have hnext := ChainComplex.next_nat_succ r
    let ψ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{v} R)
      (ComplexShape.down ℕ) (r + 2) (r + 1) r).map f
    let y : ↥(LinearMap.ker (C.sc' (r + 2) (r + 1) r).g.hom) ⧸
        (C.sc' (r + 2) (r + 1) r).moduleCatToCycles.range :=
      (C.sc' (r + 2) (r + 1) r).moduleCatHomologyIso.hom
        ((C.homologyIsoSc' (r + 2) (r + 1) r hprev hnext).hom x)
    obtain ⟨⟨z, hz'⟩, hy⟩ := Submodule.Quotient.mk_surjective _ y
    have hnat1 := homologyMap_isoSc'_natural (i := r + 2) f hprev hnext x
    have hsc := shortComplex_homologyMap_mkQ ψ ⟨z, hz'⟩
    have hx_inv : (C.homologyIsoSc' (r + 2) (r + 1) r hprev hnext).hom x =
        (C.sc' (r + 2) (r + 1) r).moduleCatHomologyIso.inv (Submodule.Quotient.mk ⟨z, hz'⟩) := by
      have hy' : Submodule.Quotient.mk ⟨z, hz'⟩ =
          (C.sc' (r + 2) (r + 1) r).moduleCatHomologyIso.hom
            ((C.homologyIsoSc' (r + 2) (r + 1) r hprev hnext).hom x) := hy
      rw [hy']
      exact (ConcreteCategory.congr_hom
        (C.sc' (r + 2) (r + 1) r).moduleCatHomologyIso.hom_inv_id
        ((C.homologyIsoSc' (r + 2) (r + 1) r hprev hnext).hom x)).symm
    have hz : z ∈ chainCycles (M := fun n ↦ ↥(C.X n)) (fun n ↦ (C.d (n + 1) n).hom) (r + 1) :=
      hz'
    have hC : chainComplexHomologyEquiv C (r + 1) x = Submodule.Quotient.mk ⟨z, hz⟩ := by
      change chainComplexQuotSucc C r y = _
      rw [← hy]
      rfl
    have hD : chainComplexHomologyEquiv D (r + 1)
          ((HomologicalComplex.homologyMap f (r + 1)) x) =
        Submodule.Quotient.mk ⟨(f.f (r + 1)).hom z, by
          have hc := LinearMap.congr_fun
            (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, f.comm] :
              ((f.f r).hom).comp (C.d (r + 1) r).hom =
                ((D.d (r + 1) r).hom).comp (f.f (r + 1)).hom) z
          rw [mem_chainCycles_succ] at hz ⊢
          simp only [LinearMap.comp_apply] at hc
          rw [← hc, hz, map_zero]⟩ := by
      change chainComplexQuotSucc D r ((D.sc' (r + 2) (r + 1) r).moduleCatHomologyIso.hom
          ((D.homologyIsoSc' (r + 2) (r + 1) r hprev hnext).hom
            ((HomologicalComplex.homologyMap f (r + 1)) x))) = _
      rw [hnat1, hx_inv, hsc]
      rfl
    rw [hC, hD, chainHomologyMap_mk]

/-- Degree-$q$ cocycle submodule $Z^q(M, d) = \ker(d^q) \le M_q$ of an $\mathbb{N}$-indexed
cochain complex. -/
@[expose]
def cochainCocycles {M : ℕ → Type v} [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    (d : ∀ q, M q →ₗ[R] M (q + 1)) (q : ℕ) : Submodule R (M q) :=
  LinearMap.ker (d q)

/-- Membership characterization for `HomologicalComplex.cochainCocycles`. -/
@[simp, grind =] theorem mem_cochainCocycles_iff {M : ℕ → Type v} [∀ q, AddCommGroup (M q)]
    [∀ q, Module R (M q)] (d : ∀ q, M q →ₗ[R] M (q + 1)) (q : ℕ) (x : M q) :
    x ∈ cochainCocycles d q ↔ d q x = 0 := LinearMap.mem_ker

/-- Coboundary submodule $B^q(M, d) \le Z^q(M, d)$: $B^0(M, d) = \bot$ and $B^{q+1}(M, d)$ is the
preimage of $\mathrm{im}(d^q)$ along $Z^{q+1}(M, d) \hookrightarrow M_{q+1}$. -/
@[expose]
def cochainCoboundaries {M : ℕ → Type v} [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    (d : ∀ q, M q →ₗ[R] M (q + 1)) : ∀ q : ℕ, Submodule R (cochainCocycles d q)
  | 0 => ⊥
  | q + 1 => (LinearMap.range (d q)).comap (cochainCocycles d (q + 1)).subtype

/-- Degree-$0$ coboundaries vanish: `cochainCoboundaries d 0 = ⊥`. -/
@[simp] theorem cochainCoboundaries_zero {M : ℕ → Type v} [∀ q, AddCommGroup (M q)]
    [∀ q, Module R (M q)] (d : ∀ q, M q →ₗ[R] M (q + 1)) :
    cochainCoboundaries d 0 = ⊥ := rfl

/-- Positive-degree coboundary membership in `HomologicalComplex.cochainCoboundaries`. -/
@[simp, grind =] theorem mem_cochainCoboundaries_succ {M : ℕ → Type v} [∀ q, AddCommGroup (M q)]
    [∀ q, Module R (M q)] (d : ∀ q, M q →ₗ[R] M (q + 1)) (q : ℕ)
    (z : cochainCocycles d (q + 1)) :
    z ∈ cochainCoboundaries d (q + 1) ↔ (z : M (q + 1)) ∈ LinearMap.range (d q) := Iff.rfl

/-- Concrete degree-$q$ cochain cohomology module $Z^q(M, d) / B^q(M, d)$. -/
abbrev CochainHomology {M : ℕ → Type v} [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    (d : ∀ q, M q →ₗ[R] M (q + 1)) (q : ℕ) : Type v :=
  ↥(cochainCocycles d q) ⧸ cochainCoboundaries d q

/-- Canonical $R$-linear isomorphism `CochainHomology d 0 ≃ₗ[R] ↥(LinearMap.ker (d 0))`. -/
def cochainHomologyZeroEquiv {M : ℕ → Type v} [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    (d : ∀ q, M q →ₗ[R] M (q + 1)) :
    CochainHomology d 0 ≃ₗ[R] ↥(LinearMap.ker (d 0)) :=
  Submodule.quotEquivOfEqBot _ (cochainCoboundaries_zero d)

/-- Induced $R$-linear map on `HomologicalComplex.CochainHomology` from a cochain map $f_{q+1}
\circ d_M^q = d_N^q \circ f_q$. -/
@[expose]
def cochainHomologyMap {M N : ℕ → Type v}
    [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    [∀ q, AddCommGroup (N q)] [∀ q, Module R (N q)]
    (dM : ∀ q, M q →ₗ[R] M (q + 1)) (dN : ∀ q, N q →ₗ[R] N (q + 1))
    (f : ∀ q, M q →ₗ[R] N q)
    (hcomm : ∀ q, (f (q + 1)).comp (dM q) = (dN q).comp (f q)) (q : ℕ) :
    CochainHomology dM q →ₗ[R] CochainHomology dN q :=
  Submodule.mapQ (cochainCoboundaries dM q) (cochainCoboundaries dN q)
    ((f q).restrict (p := cochainCocycles dM q) (q := cochainCocycles dN q) (by
      intro x hx
      rw [mem_cochainCocycles_iff] at hx ⊢
      have hc := LinearMap.congr_fun (hcomm q) x
      simp only [LinearMap.comp_apply] at hc
      rw [← hc, hx, map_zero]))
    (by
      cases q with
      | zero => simp [cochainCoboundaries_zero]
      | succ r =>
        rintro ⟨_, _⟩ ⟨y, rfl⟩
        refine ⟨f r y, ?_⟩
        simpa using (LinearMap.congr_fun (hcomm r) y).symm)

/-- Evaluation of `HomologicalComplex.cochainHomologyMap` on a cocycle class. -/
@[simp] theorem cochainHomologyMap_mk {M N : ℕ → Type v}
    [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    [∀ q, AddCommGroup (N q)] [∀ q, Module R (N q)]
    (dM : ∀ q, M q →ₗ[R] M (q + 1)) (dN : ∀ q, N q →ₗ[R] N (q + 1))
    (f : ∀ q, M q →ₗ[R] N q)
    (hcomm : ∀ q, (f (q + 1)).comp (dM q) = (dN q).comp (f q)) (q : ℕ)
    (x : M q) (hx : x ∈ cochainCocycles dM q) :
    cochainHomologyMap dM dN f hcomm q (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨f q x, by
        rw [mem_cochainCocycles_iff] at hx ⊢
        have hc := LinearMap.congr_fun (hcomm q) x
        simp only [LinearMap.comp_apply] at hc
        rw [← hc, hx, map_zero]⟩ := rfl

private noncomputable def cochainComplexQuotZero (C : CochainComplex (ModuleCat.{v} R) ℕ) :
    ↥((C.sc' 0 0 1).moduleCatLeftHomologyData.H) ≃ₗ[R]
      CochainHomology (M := fun n ↦ ↥(C.X n)) (fun n ↦ (C.d n (n + 1)).hom) 0 :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.refl R _) (by
    have hrange : LinearMap.range (C.d 0 0).hom = ⊥ := by
      have hd : C.d 0 0 = 0 := C.shape 0 0 (by simp)
      rw [hd, ModuleCat.hom_zero, LinearMap.range_zero]
    ext ⟨x, hx⟩
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨⟨x', _⟩, ⟨y, hy⟩, heq⟩
      have hxx' : x = x' := (congr_arg Subtype.val heq).symm
      subst hxx'
      have hmem : x ∈ LinearMap.range (C.d 0 0).hom := ⟨y, congr_arg Subtype.val hy⟩
      rw [hrange] at hmem
      exact Subtype.ext hmem
    · intro hx0
      have h0 : x = 0 := congr_arg Subtype.val hx0
      subst h0
      exact ⟨⟨0, Submodule.zero_mem _⟩, ⟨0, Subtype.ext (map_zero _)⟩, rfl⟩)

private noncomputable def cochainComplexQuotSucc (C : CochainComplex (ModuleCat.{v} R) ℕ) (r : ℕ) :
    ↥((C.sc' r (r + 1) (r + 2)).moduleCatLeftHomologyData.H) ≃ₗ[R]
      CochainHomology (M := fun n ↦ ↥(C.X n)) (fun n ↦ (C.d n (n + 1)).hom) (r + 1) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.refl R _) (by
    ext ⟨x, hx⟩
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨⟨x', _⟩, ⟨y, hy⟩, heq⟩
      have hxx' : x' = x := congr_arg Subtype.val heq
      subst hxx'
      exact ⟨y, congr_arg Subtype.val hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨⟨x, hx⟩, ⟨y, Subtype.ext hy⟩, rfl⟩)

/-- Explicit $R$-linear equivalence between categorical cohomology `(C.homology q)` of a
`CochainComplex (ModuleCat R) ℕ` and `HomologicalComplex.CochainHomology`. -/
noncomputable def cochainComplexHomologyEquiv (C : CochainComplex (ModuleCat.{v} R) ℕ) :
    (q : ℕ) → ↥(C.homology q) ≃ₗ[R]
      CochainHomology (M := fun n ↦ ↥(C.X n)) (fun n ↦ (C.d n (n + 1)).hom) q
  | 0 =>
    ((C.homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero
      ((ComplexShape.up ℕ).next_eq' rfl)) ≪≫
        (C.sc' 0 0 1).moduleCatHomologyIso).toLinearEquiv.trans (cochainComplexQuotZero C)
  | r + 1 =>
    ((C.homologyIsoSc' r (r + 1) (r + 2) (CochainComplex.prev_nat_succ r)
      ((ComplexShape.up ℕ).next_eq' rfl)) ≪≫
        (C.sc' r (r + 1) (r + 2)).moduleCatHomologyIso).toLinearEquiv.trans
      (cochainComplexQuotSucc C r)

/-- Naturality of `HomologicalComplex.cochainComplexHomologyEquiv` with respect to cochain complex
morphisms $f : C \to D$. -/
theorem cochainComplexHomologyEquiv_naturality {C D : CochainComplex (ModuleCat.{v} R) ℕ}
    (f : C ⟶ D) (q : ℕ) (x : ↥(C.homology q)) :
    cochainComplexHomologyEquiv D q ((HomologicalComplex.homologyMap f q) x) =
      cochainHomologyMap (M := fun n ↦ ↥(C.X n)) (N := fun n ↦ ↥(D.X n))
        (fun n ↦ (C.d n (n + 1)).hom) (fun n ↦ (D.d n (n + 1)).hom)
        (fun n ↦ (f.f n).hom)
        (fun n ↦ by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, f.comm])
        q (cochainComplexHomologyEquiv C q x) := by
  cases q with
  | zero =>
    have hprev := CochainComplex.prev_nat_zero
    have hnext : (ComplexShape.up ℕ).next 0 = 1 := (ComplexShape.up ℕ).next_eq' rfl
    let ψ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{v} R)
      (ComplexShape.up ℕ) 0 0 1).map f
    let y : ↥(LinearMap.ker (C.sc' 0 0 1).g.hom) ⧸ (C.sc' 0 0 1).moduleCatToCycles.range :=
      (C.sc' 0 0 1).moduleCatHomologyIso.hom ((C.homologyIsoSc' 0 0 1 hprev hnext).hom x)
    obtain ⟨⟨z, hz'⟩, hy⟩ := Submodule.Quotient.mk_surjective _ y
    have hnat1 := homologyMap_isoSc'_natural f hprev hnext x
    have hsc := shortComplex_homologyMap_mkQ ψ ⟨z, hz'⟩
    have hx_inv : (C.homologyIsoSc' 0 0 1 hprev hnext).hom x =
        (C.sc' 0 0 1).moduleCatHomologyIso.inv (Submodule.Quotient.mk ⟨z, hz'⟩) := by
      have hy' : Submodule.Quotient.mk ⟨z, hz'⟩ =
          (C.sc' 0 0 1).moduleCatHomologyIso.hom ((C.homologyIsoSc' 0 0 1 hprev hnext).hom x) :=
        hy
      rw [hy']
      exact (ConcreteCategory.congr_hom (C.sc' 0 0 1).moduleCatHomologyIso.hom_inv_id
        ((C.homologyIsoSc' 0 0 1 hprev hnext).hom x)).symm
    have hz : z ∈ cochainCocycles (M := fun n ↦ ↥(C.X n)) (fun n ↦ (C.d n (n + 1)).hom) 0 := hz'
    have hC : cochainComplexHomologyEquiv C 0 x = Submodule.Quotient.mk ⟨z, hz⟩ := by
      change cochainComplexQuotZero C y = _
      rw [← hy]
      rfl
    have hD : cochainComplexHomologyEquiv D 0 ((HomologicalComplex.homologyMap f 0) x) =
        Submodule.Quotient.mk ⟨(f.f 0).hom z, by
          have hc := LinearMap.congr_fun
            (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, f.comm] :
              ((f.f 1).hom).comp (C.d 0 1).hom =
                ((D.d 0 1).hom).comp (f.f 0).hom) z
          rw [mem_cochainCocycles_iff] at hz ⊢
          simp only [LinearMap.comp_apply] at hc
          rw [← hc, hz, map_zero]⟩ := by
      change cochainComplexQuotZero D ((D.sc' 0 0 1).moduleCatHomologyIso.hom
          ((D.homologyIsoSc' 0 0 1 hprev hnext).hom
            ((HomologicalComplex.homologyMap f 0) x))) = _
      rw [hnat1, hx_inv, hsc]
      rfl
    rw [hC, hD, cochainHomologyMap_mk]
  | succ r =>
    have hprev := CochainComplex.prev_nat_succ r
    have hnext : (ComplexShape.up ℕ).next (r + 1) = r + 2 := (ComplexShape.up ℕ).next_eq' rfl
    let ψ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{v} R)
      (ComplexShape.up ℕ) r (r + 1) (r + 2)).map f
    let y : ↥(LinearMap.ker (C.sc' r (r + 1) (r + 2)).g.hom) ⧸
        (C.sc' r (r + 1) (r + 2)).moduleCatToCycles.range :=
      (C.sc' r (r + 1) (r + 2)).moduleCatHomologyIso.hom
        ((C.homologyIsoSc' r (r + 1) (r + 2) hprev hnext).hom x)
    obtain ⟨⟨z, hz'⟩, hy⟩ := Submodule.Quotient.mk_surjective _ y
    have hnat1 := homologyMap_isoSc'_natural f hprev hnext x
    have hsc := shortComplex_homologyMap_mkQ ψ ⟨z, hz'⟩
    have hx_inv : (C.homologyIsoSc' r (r + 1) (r + 2) hprev hnext).hom x =
        (C.sc' r (r + 1) (r + 2)).moduleCatHomologyIso.inv (Submodule.Quotient.mk ⟨z, hz'⟩) := by
      have hy' : Submodule.Quotient.mk ⟨z, hz'⟩ =
          (C.sc' r (r + 1) (r + 2)).moduleCatHomologyIso.hom
            ((C.homologyIsoSc' r (r + 1) (r + 2) hprev hnext).hom x) := hy
      rw [hy']
      exact (ConcreteCategory.congr_hom
        (C.sc' r (r + 1) (r + 2)).moduleCatHomologyIso.hom_inv_id
        ((C.homologyIsoSc' r (r + 1) (r + 2) hprev hnext).hom x)).symm
    have hz : z ∈ cochainCocycles (M := fun n ↦ ↥(C.X n)) (fun n ↦ (C.d n (n + 1)).hom) (r + 1) :=
      hz'
    have hC : cochainComplexHomologyEquiv C (r + 1) x = Submodule.Quotient.mk ⟨z, hz⟩ := by
      change cochainComplexQuotSucc C r y = _
      rw [← hy]
      rfl
    have hD : cochainComplexHomologyEquiv D (r + 1)
          ((HomologicalComplex.homologyMap f (r + 1)) x) =
        Submodule.Quotient.mk ⟨(f.f (r + 1)).hom z, by
          have hc := LinearMap.congr_fun
            (by rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, f.comm] :
              ((f.f (r + 2)).hom).comp (C.d (r + 1) (r + 2)).hom =
                ((D.d (r + 1) (r + 2)).hom).comp (f.f (r + 1)).hom) z
          rw [mem_cochainCocycles_iff] at hz ⊢
          simp only [LinearMap.comp_apply] at hc
          rw [← hc, hz, map_zero]⟩ := by
      change cochainComplexQuotSucc D r ((D.sc' r (r + 1) (r + 2)).moduleCatHomologyIso.hom
          ((D.homologyIsoSc' r (r + 1) (r + 2) hprev hnext).hom
            ((HomologicalComplex.homologyMap f (r + 1)) x))) = _
      rw [hnat1, hx_inv, hsc]
      rfl
    rw [hC, hD, cochainHomologyMap_mk]

end HomologicalComplex

end
