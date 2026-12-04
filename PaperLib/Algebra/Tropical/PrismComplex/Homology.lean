module

public import PaperLib.Algebra.Tropical.PrismComplex.Defs
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Closed Tropical Modification Prism Complexes: Homology Invariance and Categorical Bridge

This module establishes $R$-linear Borel--Moore homology invariance in all degrees
$q \in \mathbb{N}$ for closed tropical modification prism complexes
$\mathrm{CTM}(C^\Sigma, K, D, \theta)$, both on explicit `ker d / range d` module homology
(`ChainComplex.ChainHomologyModule`) and in Mathlib's categorical
`ChainComplex (ModuleCat R) ℕ` via `Homotopy`, `HomotopyEquiv`, `QuasiIso`, and
`ShortComplex.moduleCatHomologyIso`, accompanied by nontrivial positive and negative witnesses over
$\mathbb{Z}$.

## Main declarations

* `ChainComplex.chainCyclesSubmodule`, `ChainComplex.chainBoundariesSubmodule`,
  `ChainComplex.ChainHomologyModule`, `ChainComplex.chainHomologyModuleZeroEquiv`,
  `ChainComplex.chainHomologyMapLinear`, `ChainComplex.closedTropModChainHomologyEquiv`: explicit
  `ker d / range d` homology $R$-modules and $R$-linear homology isomorphisms
  $H_q(\mathrm{CTM}) \simeq_R H_q(C^\Sigma)$.
* `ChainComplex.complexModObj`, `ChainComplex.complexModDiff`,
  `ChainComplex.IsComplexTwistedPrismMap`, `ChainComplex.closedTropModComplex`,
  `ChainComplex.closedTropModProj`, `ChainComplex.closedTropModSection`,
  `ChainComplex.closedTropModHomotopy`, `ChainComplex.closedTropModHomotopyEquiv`,
  `ChainComplex.closedTropModHomologyIso`, `ChainComplex.closedTropModHomologyLinearEquiv`,
  `ChainComplex.moduleCatChainHomologyEquiv`: categorical chain complex, chain maps, chain homotopy
  equivalence, quasi-isomorphism instances, and categorical / $R$-linear homology isomorphisms.
* `ChainComplex.exists_int_twistedPrism_nontrivial_witness`,
  `ChainComplex.exists_int_not_isTwistedPrismMap_witness`: nontrivial positive and negative
  witnesses over $\mathbb{Z}$.
-/

@[expose] public section

universe v u

namespace ChainComplex

/-! ### Explicit `ker d / range d` module homology and prism homology isomorphism -/

section ExplicitModuleHomology

variable {R : Type u} [Ring R]

/-- Degree-$q$ cycle submodule $Z_q(M, d) \le M_q$ of an $\mathbb{N}$-graded module family:
$Z_0(M, d) = \top$ and $Z_{q+1}(M, d) = \ker(d_q)$. -/
def chainCyclesSubmodule {M : ℕ → Type v} [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    (d : ∀ q, M (q + 1) →ₗ[R] M q) : ∀ q : ℕ, Submodule R (M q)
  | 0 => ⊤
  | q + 1 => LinearMap.ker (d q)

/-- Every element in degree $0$ is a cycle of `ChainComplex.chainCyclesSubmodule`. -/
@[simp] lemma mem_chainCyclesSubmodule_zero {M : ℕ → Type v} [∀ q, AddCommGroup (M q)]
    [∀ q, Module R (M q)] (d : ∀ q, M (q + 1) →ₗ[R] M q) (x : M 0) :
    x ∈ chainCyclesSubmodule d 0 := trivial

/-- Membership characterization for `ChainComplex.chainCyclesSubmodule` in positive degree. -/
@[simp, grind =] lemma mem_chainCyclesSubmodule_succ {M : ℕ → Type v} [∀ q, AddCommGroup (M q)]
    [∀ q, Module R (M q)] (d : ∀ q, M (q + 1) →ₗ[R] M q) (q : ℕ) (x : M (q + 1)) :
    x ∈ chainCyclesSubmodule d (q + 1) ↔ d q x = 0 := LinearMap.mem_ker

/-- Submodule of boundaries $B_q(M, d) \le Z_q(M, d)$ pulled back from $\mathrm{im}(d_q) \le M_q$
along the cycle inclusion $Z_q(M, d) \hookrightarrow M_q$. -/
def chainBoundariesSubmodule {M : ℕ → Type v} [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    (d : ∀ q, M (q + 1) →ₗ[R] M q) (q : ℕ) : Submodule R (chainCyclesSubmodule d q) :=
  (LinearMap.range (d q)).comap (chainCyclesSubmodule d q).subtype

/-- Membership characterization for `ChainComplex.chainBoundariesSubmodule`. -/
@[simp, grind =] lemma mem_chainBoundariesSubmodule_iff {M : ℕ → Type v} [∀ q, AddCommGroup (M q)]
    [∀ q, Module R (M q)] (d : ∀ q, M (q + 1) →ₗ[R] M q) (q : ℕ)
    (z : chainCyclesSubmodule d q) :
    z ∈ chainBoundariesSubmodule d q ↔ (z : M q) ∈ LinearMap.range (d q) := Iff.rfl

/-- Concrete degree-$q$ homology $R$-module $H_q(M, d) := Z_q(M, d) / B_q(M, d)$. -/
abbrev ChainHomologyModule {M : ℕ → Type v} [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    (d : ∀ q, M (q + 1) →ₗ[R] M q) (q : ℕ) : Type v :=
  ↥(chainCyclesSubmodule d q) ⧸ chainBoundariesSubmodule d q

/-- Canonical $R$-linear isomorphism $H_0(M, d) \simeq_R M_0 / \mathrm{im}(d_0)$ in degree $0$. -/
def chainHomologyModuleZeroEquiv {M : ℕ → Type v} [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    (d : ∀ q, M (q + 1) →ₗ[R] M q) :
    ChainHomologyModule d 0 ≃ₗ[R] (M 0 ⧸ LinearMap.range (d 0)) where
  toFun := Submodule.liftQ (chainBoundariesSubmodule d 0)
    ((LinearMap.range (d 0)).mkQ.comp (chainCyclesSubmodule d 0).subtype)
    (fun z hz ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hz)
  invFun := Submodule.liftQ (LinearMap.range (d 0))
    ((chainBoundariesSubmodule d 0).mkQ.comp
      ((LinearMap.id : M 0 →ₗ[R] M 0).codRestrict (chainCyclesSubmodule d 0) fun _ ↦ trivial))
    (fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hx)
  left_inv q := by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, _⟩, rfl⟩
    rfl
  right_inv q := by
    rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    rfl
  map_add' := map_add _
  map_smul' := map_smul _

/-- Induced homology linear map $H_q(M, d_M) \to_R H_q(N, d_N)$ for any family of $R$-linear chain
maps $f_q : M_q \to_R N_q$ satisfying $f_q \circ d_M(q) = d_N(q) \circ f_{q+1}$. -/
def chainHomologyMapLinear {M N : ℕ → Type v}
    [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    [∀ q, AddCommGroup (N q)] [∀ q, Module R (N q)]
    (dM : ∀ q, M (q + 1) →ₗ[R] M q) (dN : ∀ q, N (q + 1) →ₗ[R] N q)
    (f : ∀ q, M q →ₗ[R] N q)
    (hcomm : ∀ q, (f q).comp (dM q) = (dN q).comp (f (q + 1))) (q : ℕ) :
    ChainHomologyModule dM q →ₗ[R] ChainHomologyModule dN q :=
  Submodule.mapQ (chainBoundariesSubmodule dM q) (chainBoundariesSubmodule dN q)
    ((f q).restrict (p := chainCyclesSubmodule dM q) (q := chainCyclesSubmodule dN q) (by
      cases q with
      | zero => intro _ _; trivial
      | succ r =>
        intro x hx
        rw [mem_chainCyclesSubmodule_succ] at hx ⊢
        have hc := LinearMap.congr_fun (hcomm r) x
        simp only [LinearMap.comp_apply] at hc
        rw [← hc, hx, map_zero]))
    (by
      rintro ⟨x, hx⟩ ⟨y, rfl⟩
      refine ⟨f (q + 1) y, ?_⟩
      simpa using (LinearMap.congr_fun (hcomm q) y).symm)

/-- Evaluation of `ChainComplex.chainHomologyMapLinear` on a homology class represented by a cycle
`x`. -/
@[simp] lemma chainHomologyMapLinear_mk {M N : ℕ → Type v}
    [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)]
    [∀ q, AddCommGroup (N q)] [∀ q, Module R (N q)]
    (dM : ∀ q, M (q + 1) →ₗ[R] M q) (dN : ∀ q, N (q + 1) →ₗ[R] N q)
    (f : ∀ q, M q →ₗ[R] N q)
    (hcomm : ∀ q, (f q).comp (dM q) = (dN q).comp (f (q + 1))) (q : ℕ)
    (x : M q) (hx : x ∈ chainCyclesSubmodule dM q) :
    chainHomologyMapLinear dM dN f hcomm q (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨f q x, by
        cases q with
        | zero => trivial
        | succ r =>
          rw [mem_chainCyclesSubmodule_succ] at hx ⊢
          have hc := LinearMap.congr_fun (hcomm r) x
          simp only [LinearMap.comp_apply] at hc
          rw [← hc, hx, map_zero]⟩ := rfl

section PrismHomologyEquiv

variable {CB K D : ℕ → Type v}
variable [∀ q, AddCommGroup (CB q)] [∀ q, Module R (CB q)]
variable [∀ q, AddCommGroup (K q)] [∀ q, Module R (K q)]
variable [∀ q, AddCommGroup (D q)] [∀ q, Module R (D q)]

/-- Induced pushforward $R$-linear map $\pi_* : H_q(\mathrm{CTM}) \to_R H_q(C^\Sigma)$ on concrete
`ChainHomologyModule` homology. -/
def closedTropModHomologyProjLinear
    (dB : ∀ q, CB (q + 1) →ₗ[R] CB q) (dK : ∀ q, K (q + 1) →ₗ[R] K q)
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) (θ : ∀ q, CB (q + 1) →ₗ[R] K q) (q : ℕ) :
    ChainHomologyModule (closedTropModDiff dB dK dD θ) q →ₗ[R] ChainHomologyModule dB q :=
  chainHomologyMapLinear (closedTropModDiff dB dK dD θ) dB (closedTropModProjLinear R CB K D)
    (closedTropModProjLinear_comp_diff dB dK dD θ) q

/-- Induced section $R$-linear map $\sigma_* : H_q(C^\Sigma) \to_R H_q(\mathrm{CTM})$ on concrete
`ChainHomologyModule` homology when `IsTwistedPrismMap dB dK θ` holds. -/
def closedTropModHomologySectionLinear
    {dB : ∀ q, CB (q + 1) →ₗ[R] CB q} {dK : ∀ q, K (q + 1) →ₗ[R] K q}
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) {θ : ∀ q, CB (q + 1) →ₗ[R] K q}
    (hθ : IsTwistedPrismMap dB dK θ) (q : ℕ) :
    ChainHomologyModule dB q →ₗ[R] ChainHomologyModule (closedTropModDiff dB dK dD θ) q :=
  chainHomologyMapLinear dB (closedTropModDiff dB dK dD θ) (closedTropModSectionLinear D θ)
    (fun n ↦ (closedTropModDiff_comp_sectionLinear dD hθ n).symm) q

/-- Pushforward-section retraction $\pi_* \circ \sigma_* = \mathrm{id}_{H_q(C^\Sigma)}$ on
concrete module homology. -/
@[simp] theorem closedTropModHomologyProj_comp_section
    {dB : ∀ q, CB (q + 1) →ₗ[R] CB q} {dK : ∀ q, K (q + 1) →ₗ[R] K q}
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) {θ : ∀ q, CB (q + 1) →ₗ[R] K q}
    (hθ : IsTwistedPrismMap dB dK θ) (q : ℕ) :
    (closedTropModHomologyProjLinear dB dK dD θ q).comp
      (closedTropModHomologySectionLinear dD hθ q) = LinearMap.id := by
  ext ⟨b, hb⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
    closedTropModHomologySectionLinear, closedTropModHomologyProjLinear, chainHomologyMapLinear_mk]
  congr 1
  apply Subtype.ext
  exact closedTropModProjLinear_sectionLinear_apply θ q b

private lemma neg_eq_sub_of_add_eq {G : Type*} [AddCommGroup G] {a b x : G}
    (h : a + b = x) : -a = b - x := by
  rw [← h, add_comm, sub_add_eq_sub_sub, sub_self, zero_sub]

/-- Section-pushforward homotopy identity $\sigma_* \circ \pi_* = \mathrm{id}_{H_q(\mathrm{CTM})}$
on concrete module homology. -/
@[simp] theorem closedTropModHomologySection_comp_proj
    {dB : ∀ q, CB (q + 1) →ₗ[R] CB q} {dK : ∀ q, K (q + 1) →ₗ[R] K q}
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) {θ : ∀ q, CB (q + 1) →ₗ[R] K q}
    (hθ : IsTwistedPrismMap dB dK θ) (q : ℕ) :
    (closedTropModHomologySectionLinear dD hθ q).comp
      (closedTropModHomologyProjLinear dB dK dD θ q) = LinearMap.id := by
  ext ⟨x, hx⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
    closedTropModHomologySectionLinear, closedTropModHomologyProjLinear, chainHomologyMapLinear_mk]
  rw [Submodule.Quotient.eq, mem_chainBoundariesSubmodule_iff]
  change closedTropModSectionLinear D θ q (closedTropModProjLinear R CB K D q x) - x ∈
    LinearMap.range (closedTropModDiff dB dK dD θ q)
  cases q with
  | zero =>
    refine ⟨-closedTropModHomotopyLinear R CB K D 0 x, ?_⟩
    have hid := LinearMap.congr_fun
      (closedTropModDiff_zero_comp_homotopyLinear_zero_add dB dK dD θ) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hid
    rw [map_neg]; exact neg_eq_sub_of_add_eq hid
  | succ r =>
    have hx_ker : closedTropModDiff dB dK dD θ r x = 0 := hx
    refine ⟨-closedTropModHomotopyLinear R CB K D (r + 1) x, ?_⟩
    have hid := LinearMap.congr_fun
      (closedTropModHomotopyLinear_comp_diff_add_succ dB dK dD θ r) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hx_ker,
      map_zero, zero_add] at hid
    rw [map_neg]; exact neg_eq_sub_of_add_eq hid

/-- **Explicit Borel--Moore Homology Invariance**: under `IsTwistedPrismMap dB dK θ`, proper
pushforward $\pi_*$ and the prism section $\sigma_*$ form mutually inverse $R$-linear isomorphisms
$H_q(\mathrm{CTM}) \simeq_R H_q(C^\Sigma)$ in every degree $q \in \mathbb{N}$. -/
def closedTropModChainHomologyEquiv
    {dB : ∀ q, CB (q + 1) →ₗ[R] CB q} {dK : ∀ q, K (q + 1) →ₗ[R] K q}
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) {θ : ∀ q, CB (q + 1) →ₗ[R] K q}
    (hθ : IsTwistedPrismMap dB dK θ) (q : ℕ) :
    ChainHomologyModule (closedTropModDiff dB dK dD θ) q ≃ₗ[R] ChainHomologyModule dB q :=
  LinearEquiv.ofLinearMap
    (closedTropModHomologyProjLinear dB dK dD θ q)
    (closedTropModHomologySectionLinear dD hθ q)
    (closedTropModHomologyProj_comp_section dD hθ q)
    (closedTropModHomologySection_comp_proj dD hθ q)

/-- Forward evaluation of `ChainComplex.closedTropModChainHomologyEquiv`. -/
@[simp, grind =] lemma closedTropModChainHomologyEquiv_apply
    {dB : ∀ q, CB (q + 1) →ₗ[R] CB q} {dK : ∀ q, K (q + 1) →ₗ[R] K q}
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) {θ : ∀ q, CB (q + 1) →ₗ[R] K q}
    (hθ : IsTwistedPrismMap dB dK θ) (q : ℕ)
    (z : ChainHomologyModule (closedTropModDiff dB dK dD θ) q) :
    closedTropModChainHomologyEquiv dD hθ q z =
      closedTropModHomologyProjLinear dB dK dD θ q z := rfl

/-- Inverse evaluation of `ChainComplex.closedTropModChainHomologyEquiv`. -/
@[simp, grind =] lemma closedTropModChainHomologyEquiv_symm_apply
    {dB : ∀ q, CB (q + 1) →ₗ[R] CB q} {dK : ∀ q, K (q + 1) →ₗ[R] K q}
    (dD : ∀ q, D (q + 1) →ₗ[R] D q) {θ : ∀ q, CB (q + 1) →ₗ[R] K q}
    (hθ : IsTwistedPrismMap dB dK θ) (q : ℕ) (z : ChainHomologyModule dB q) :
    (closedTropModChainHomologyEquiv dD hθ q).symm z =
      closedTropModHomologySectionLinear dD hθ q z := rfl

end PrismHomologyEquiv

end ExplicitModuleHomology

/-! ### Categorical `ChainComplex (ModuleCat R) ℕ` construction, homotopy equivalence & homology -/

section ModuleCatChainComplexBridge

open CategoryTheory HomologicalComplex

variable {R : Type u} [Ring R]

/-- Underlying degree-$n$ $R$-module carrier of $C :
\mathrm{ChainComplex}\,(\mathrm{ModuleCat}\,R)\,\mathbb{N}$. -/
abbrev complexModObj (C : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) : Type v :=
  C.X n

/-- Underlying degree-$n$ $R$-linear differential $C_{n+1} \to_R C_n$ of
$C : \mathrm{ChainComplex}\,(\mathrm{ModuleCat}\,R)\,\mathbb{N}$. -/
abbrev complexModDiff (C : ChainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) :
    complexModObj C (n + 1) →ₗ[R] complexModObj C n :=
  (C.d (n + 1) n).hom

/-- Twisted prism boundary condition for genuine $\mathbb{N}$-indexed chain complexes
$C^\Sigma, K : \mathrm{ChainComplex}\,(\mathrm{ModuleCat}\,R)\,\mathbb{N}$ and $R$-linear twisting
maps $\theta_q : C_{q+1}^\Sigma \to_R K_q$. -/
def IsComplexTwistedPrismMap (CB K : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q) : Prop :=
  IsTwistedPrismMap (complexModDiff CB) (complexModDiff K) θ

/-- Explicit characterization of `ChainComplex.IsComplexTwistedPrismMap`. -/
@[simp, grind =] lemma isComplexTwistedPrismMap_iff (CB K : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q) :
    IsComplexTwistedPrismMap CB K θ ↔
      ∀ q : ℕ, (θ q).comp (CB.d (q + 2) (q + 1)).hom +
        (K.d (q + 1) q).hom.comp (θ (q + 1)) = 0 := Iff.rfl

private lemma complexModDiff_comp_eq_zero (C : ChainComplex (ModuleCat.{v} R) ℕ) (q : ℕ) :
    (complexModDiff C q).comp (complexModDiff C (q + 1)) = 0 := by
  rw [← ModuleCat.hom_comp, C.d_comp_d, ModuleCat.hom_zero]

/-- Categorical square-zero equivalence: for $C^\Sigma, K, D :
\mathrm{ChainComplex}\,(\mathrm{ModuleCat}\,R)\,\mathbb{N}$, the prism differentials satisfy
$d_q^{\mathrm{CTM}} \circ d_{q+1}^{\mathrm{CTM}} = 0$ if and only if
$\theta_q \circ d_{q+1}^\Sigma + d_q^K \circ \theta_{q+1} = 0$. -/
theorem closedTropModDiff_complex_comp_eq_zero_iff
    (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q) (q : ℕ) :
    (closedTropModDiff (complexModDiff CB) (complexModDiff K) (complexModDiff D) θ q).comp
      (closedTropModDiff (complexModDiff CB) (complexModDiff K) (complexModDiff D) θ (q + 1)) = 0 ↔
      (θ q).comp (CB.d (q + 2) (q + 1)).hom + (K.d (q + 1) q).hom.comp (θ (q + 1)) = 0 :=
  closedTropModDiff_comp_eq_zero_iff
    (complexModDiff_comp_eq_zero CB) (complexModDiff_comp_eq_zero K)
    (complexModDiff_comp_eq_zero D) θ q

/-- The closed tropical modification prism chain complex
$\mathrm{CTM}(C^\Sigma, K, D, \theta) : \mathrm{ChainComplex}\,(\mathrm{ModuleCat}\,R)\,\mathbb{N}$
assembled from chain complexes $C^\Sigma, K, D$ and a compatible twisting family $\theta$. -/
noncomputable abbrev closedTropModComplex (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) :
    ChainComplex (ModuleCat.{v} R) ℕ :=
  ChainComplex.of
    (fun q ↦ ModuleCat.of R
      (ClosedTropModModule (complexModObj CB) (complexModObj K) (complexModObj D) q))
    (fun q ↦ ModuleCat.ofHom
      (closedTropModDiff (complexModDiff CB) (complexModDiff K) (complexModDiff D) θ q))
    (fun q ↦ ModuleCat.hom_ext <| by
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_zero]
      exact (closedTropModDiff_complex_comp_eq_zero_iff CB K D θ q).mpr (hθ q))

/-- Degree-$q$ object formula for `ChainComplex.closedTropModComplex`. -/
lemma closedTropModComplex_X (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) (q : ℕ) :
    (closedTropModComplex CB K D θ hθ).X q =
      ModuleCat.of R
        (ClosedTropModModule (complexModObj CB) (complexModObj K) (complexModObj D) q) := rfl

/-- Degree-$q$ differential formula for `ChainComplex.closedTropModComplex`. -/
lemma closedTropModComplex_d (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) (q : ℕ) :
    (closedTropModComplex CB K D θ hθ).d (q + 1) q =
      ModuleCat.ofHom
        (closedTropModDiff (complexModDiff CB) (complexModDiff K) (complexModDiff D) θ q) := by
  dsimp [closedTropModComplex]
  exact ChainComplex.of_d _ _ q

/-- Proper pushforward chain map
$\pi_\bullet : \mathrm{CTM}(C^\Sigma, K, D, \theta) \longrightarrow C^\Sigma$ in
`ChainComplex (ModuleCat R) ℕ`. -/
noncomputable def closedTropModProj (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) :
    closedTropModComplex CB K D θ hθ ⟶ CB :=
  ChainComplex.ofHom
    (fun q ↦ ModuleCat.ofHom
      (closedTropModProjLinear R (complexModObj CB) (complexModObj K) (complexModObj D) q))
    (fun q ↦ by
      apply ModuleCat.hom_ext
      simp only [ChainComplex.of_d, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
      exact (closedTropModProjLinear_comp_diff
        (complexModDiff CB) (complexModDiff K) (complexModDiff D) θ q).symm)

/-- Degree-$q$ component of the pushforward chain map `ChainComplex.closedTropModProj`. -/
@[simp] lemma closedTropModProj_f (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) (q : ℕ) :
    (closedTropModProj CB K D θ hθ).f q =
      ModuleCat.ofHom
        (closedTropModProjLinear R (complexModObj CB) (complexModObj K) (complexModObj D) q) :=
  rfl

/-- Prism section chain map
$\sigma_\bullet : C^\Sigma \longrightarrow \mathrm{CTM}(C^\Sigma, K, D, \theta)$ in
`ChainComplex (ModuleCat R) ℕ`. -/
noncomputable def closedTropModSection (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) :
    CB ⟶ closedTropModComplex CB K D θ hθ :=
  ChainComplex.ofHom
    (fun q ↦ ModuleCat.ofHom (closedTropModSectionLinear (complexModObj D) θ q))
    (fun q ↦ by
      apply ModuleCat.hom_ext
      simp only [ChainComplex.of_d, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
      exact closedTropModDiff_comp_sectionLinear (complexModDiff D) hθ q)

/-- Degree-$q$ component of the section chain map `ChainComplex.closedTropModSection`. -/
@[simp] lemma closedTropModSection_f (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) (q : ℕ) :
    (closedTropModSection CB K D θ hθ).f q =
      ModuleCat.ofHom (closedTropModSectionLinear (complexModObj D) θ q) := rfl

/-- Categorical retraction identity $\sigma_\bullet \gg \pi_\bullet = \mathbb{1}_{C^\Sigma}$
($\pi_\bullet \circ \sigma_\bullet = \mathrm{id}_{C^\Sigma}$). -/
@[simp] theorem closedTropModSection_comp_proj (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) :
    closedTropModSection CB K D θ hθ ≫ closedTropModProj CB K D θ hθ = 𝟙 CB := by
  ext q : 2
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, closedTropModSection_f,
    closedTropModProj_f, ModuleCat.hom_comp, ModuleCat.hom_id, ModuleCat.hom_ofHom]
  exact closedTropModProjLinear_comp_sectionLinear (D := complexModObj D) θ q

/-- Explicit categorical prism chain homotopy
`Homotopy (𝟙 CTM) (closedTropModProj ≫ closedTropModSection)` in
`ChainComplex (ModuleCat R) ℕ`. -/
noncomputable def closedTropModHomotopy (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) :
    Homotopy (𝟙 (closedTropModComplex CB K D θ hθ))
      (closedTropModProj CB K D θ hθ ≫ closedTropModSection CB K D θ hθ) where
  hom i j :=
    if h : i + 1 = j then
      ModuleCat.ofHom
        (closedTropModHomotopyLinear R (complexModObj CB) (complexModObj K) (complexModObj D) i) ≫
        ((closedTropModComplex CB K D θ hθ).XIsoOfEq h).hom
    else 0
  zero i j hij := dite_eq_right_iff.mpr fun h ↦ (hij h).elim
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add]
      simp only [Nat.zero_add, dite_true, XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id,
        HomologicalComplex.id_f, HomologicalComplex.comp_f,
        closedTropModProj_f, closedTropModSection_f]
      apply ModuleCat.hom_ext
      simp only [ChainComplex.of_d, ModuleCat.hom_id, ModuleCat.hom_add, ModuleCat.hom_comp,
        ModuleCat.hom_ofHom]
      exact (closedTropModDiff_zero_comp_homotopyLinear_zero_add
        (complexModDiff CB) (complexModDiff K) (complexModDiff D) θ).symm
    | succ q =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_true, XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id,
        HomologicalComplex.id_f, HomologicalComplex.comp_f,
        closedTropModProj_f, closedTropModSection_f]
      apply ModuleCat.hom_ext
      simp only [ChainComplex.of_d, ModuleCat.hom_id, ModuleCat.hom_add, ModuleCat.hom_comp,
        ModuleCat.hom_ofHom]
      exact (closedTropModHomotopyLinear_comp_diff_add_succ
        (complexModDiff CB) (complexModDiff K) (complexModDiff D) θ q).symm

/-- **Prism Chain Homotopy Equivalence**: $\mathrm{CTM}(C^\Sigma, K, D, \theta) \simeq C^\Sigma$
in `ChainComplex (ModuleCat R) ℕ` via pushforward $\pi_\bullet$ and section $\sigma_\bullet$. -/
noncomputable def closedTropModHomotopyEquiv (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) :
    HomotopyEquiv (closedTropModComplex CB K D θ hθ) CB where
  hom := closedTropModProj CB K D θ hθ
  inv := closedTropModSection CB K D θ hθ
  homotopyHomInvId := (closedTropModHomotopy CB K D θ hθ).symm
  homotopyInvHomId := Homotopy.ofEq (closedTropModSection_comp_proj CB K D θ hθ)

/-- Forward chain map of `ChainComplex.closedTropModHomotopyEquiv`. -/
@[simp] lemma closedTropModHomotopyEquiv_hom (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) :
    (closedTropModHomotopyEquiv CB K D θ hθ).hom = closedTropModProj CB K D θ hθ := rfl

/-- Inverse chain map of `ChainComplex.closedTropModHomotopyEquiv`. -/
@[simp] lemma closedTropModHomotopyEquiv_inv (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) :
    (closedTropModHomotopyEquiv CB K D θ hθ).inv = closedTropModSection CB K D θ hθ := rfl

/-- Proper pushforward $\pi_\bullet : \mathrm{CTM}(C^\Sigma, K, D, \theta) \to C^\Sigma$ is a
quasi-isomorphism in `ChainComplex (ModuleCat R) ℕ`. -/
instance instQuasiIsoClosedTropModProj (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) :
    QuasiIso (closedTropModProj CB K D θ hθ) :=
  (closedTropModHomotopyEquiv CB K D θ hθ).quasiIso_hom

/-- The prism section $\sigma_\bullet : C^\Sigma \to \mathrm{CTM}(C^\Sigma, K, D, \theta)$ is a
quasi-isomorphism in `ChainComplex (ModuleCat R) ℕ`. -/
instance instQuasiIsoClosedTropModSection (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) :
    QuasiIso (closedTropModSection CB K D θ hθ) :=
  (closedTropModHomotopyEquiv CB K D θ hθ).quasiIso_inv

/-- Categorical homology isomorphism
$H_q(\mathrm{CTM}(C^\Sigma, K, D, \theta)) \cong H_q(C^\Sigma)$ in `ModuleCat R` for every degree
$q \in \mathbb{N}$. -/
noncomputable def closedTropModHomologyIso (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) (q : ℕ) :
    (closedTropModComplex CB K D θ hθ).homology q ≅ CB.homology q :=
  (closedTropModHomotopyEquiv CB K D θ hθ).toHomologyIso q

/-- Forward morphism of `ChainComplex.closedTropModHomologyIso`. -/
@[simp] lemma closedTropModHomologyIso_hom (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) (q : ℕ) :
    (closedTropModHomologyIso CB K D θ hθ q).hom =
      HomologicalComplex.homologyMap (closedTropModProj CB K D θ hθ) q := rfl

/-- Inverse morphism of `ChainComplex.closedTropModHomologyIso`. -/
@[simp] lemma closedTropModHomologyIso_inv (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) (q : ℕ) :
    (closedTropModHomologyIso CB K D θ hθ q).inv =
      HomologicalComplex.homologyMap (closedTropModSection CB K D θ hθ) q := rfl

/-- `closedTropModHomologyIso` agrees with `isoOfQuasiIsoAt` on `closedTropModProj`. -/
theorem closedTropModHomologyIso_eq_isoOfQuasiIsoAt (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) (q : ℕ) :
    closedTropModHomologyIso CB K D θ hθ q =
      isoOfQuasiIsoAt (closedTropModProj CB K D θ hθ) q := by
  ext : 1
  rfl

/-- $R$-linear homology isomorphism
$H_q(\mathrm{CTM}(C^\Sigma, K, D, \theta)) \simeq_R H_q(C^\Sigma)$ on `ModuleCat` homology in all
degrees $q \in \mathbb{N}$. -/
noncomputable def closedTropModHomologyLinearEquiv (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) (q : ℕ) :
    ↥((closedTropModComplex CB K D θ hθ).homology q) ≃ₗ[R] ↥(CB.homology q) :=
  (closedTropModHomologyIso CB K D θ hθ q).toLinearEquiv

/-- Forward evaluation of `ChainComplex.closedTropModHomologyLinearEquiv`. -/
@[simp, grind =]
lemma closedTropModHomologyLinearEquiv_apply (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) (q : ℕ)
    (z : ↥((closedTropModComplex CB K D θ hθ).homology q)) :
    closedTropModHomologyLinearEquiv CB K D θ hθ q z =
      ModuleCat.Hom.hom (HomologicalComplex.homologyMap (closedTropModProj CB K D θ hθ) q) z := rfl

/-- Inverse evaluation of `ChainComplex.closedTropModHomologyLinearEquiv`. -/
@[simp, grind =]
lemma closedTropModHomologyLinearEquiv_symm_apply (CB K D : ChainComplex (ModuleCat.{v} R) ℕ)
    (θ : ∀ q : ℕ, complexModObj CB (q + 1) →ₗ[R] complexModObj K q)
    (hθ : IsComplexTwistedPrismMap CB K θ) (q : ℕ) (z : ↥(CB.homology q)) :
    (closedTropModHomologyLinearEquiv CB K D θ hθ q).symm z =
      ModuleCat.Hom.hom (HomologicalComplex.homologyMap (closedTropModSection CB K D θ hθ) q) z :=
  rfl

/-- Explicit $R$-linear equivalence between categorical `C.homology q` of any
`C : ChainComplex (ModuleCat R) ℕ` and concrete `ChainHomologyModule` $\ker d / \mathrm{im}\,d$
via `ShortComplex.moduleCatHomologyIso`. -/
noncomputable def moduleCatChainHomologyEquiv (C : ChainComplex (ModuleCat.{v} R) ℕ) (q : ℕ) :
    ↥(C.homology q) ≃ₗ[R] ChainHomologyModule (complexModDiff C) q := by
  cases q with
  | zero =>
    have hprev : (ComplexShape.down ℕ).prev 0 = 1 := ChainComplex.prev ℕ 0
    have hnext : (ComplexShape.down ℕ).next 0 = 0 := ChainComplex.next_nat_zero
    let eSc : C.sc 0 ≅ C.sc' 1 0 0 := C.isoSc' 1 0 0 hprev hnext
    let eH : C.homology 0 ≅ (C.sc' 1 0 0).moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso eSc ≪≫ (C.sc' 1 0 0).moduleCatHomologyIso
    have hker : LinearMap.ker (C.d 0 0).hom = ⊤ := by
      have hd00 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
      rw [hd00, ModuleCat.hom_zero, LinearMap.ker_zero]
    let eSub : ↥(LinearMap.ker (C.d 0 0).hom) ≃ₗ[R]
        ↥(chainCyclesSubmodule (complexModDiff C) 0) :=
      LinearEquiv.ofEq _ _ hker
    refine eH.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ eSub ?_)
    ext ⟨x, hx⟩
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨⟨x', hx'⟩, ⟨y, hy⟩, heq⟩
      have hxx' : x' = x := congr_arg Subtype.val heq
      subst hxx'
      exact ⟨y, congr_arg Subtype.val hy⟩
    · rintro ⟨y, hy⟩
      refine ⟨⟨x, hker.symm ▸ trivial⟩, ⟨y, Subtype.ext hy⟩, Subtype.ext rfl⟩
  | succ r =>
    have hprev : (ComplexShape.down ℕ).prev (r + 1) = r + 2 := ChainComplex.prev ℕ (r + 1)
    have hnext : (ComplexShape.down ℕ).next (r + 1) = r := ChainComplex.next_nat_succ r
    let eSc : C.sc (r + 1) ≅ C.sc' (r + 2) (r + 1) r := C.isoSc' (r + 2) (r + 1) r hprev hnext
    let eH : C.homology (r + 1) ≅ (C.sc' (r + 2) (r + 1) r).moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso eSc ≪≫ (C.sc' (r + 2) (r + 1) r).moduleCatHomologyIso
    refine eH.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ (LinearEquiv.refl R _) ?_)
    ext ⟨x, hx⟩
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨⟨x', hx'⟩, ⟨y, hy⟩, heq⟩
      have hxx' : x' = x := congr_arg Subtype.val heq
      subst hxx'
      exact ⟨y, congr_arg Subtype.val hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨⟨x, hx⟩, ⟨y, Subtype.ext hy⟩, rfl⟩

end ModuleCatChainComplexBridge

/-! ### Nontrivial positive and negative witnesses over `ℤ` -/

section IntWitnesses

/-- Constant $\mathbb{N}$-graded $\mathbb{Z}$-module family $q \mapsto \mathbb{Z}$. -/
abbrev ConstIntChain : ℕ → Type := fun _ ↦ ℤ

/-- Concrete $\mathbb{N}$-graded differential on `ConstIntChain` with
$d_0 = k \cdot \mathrm{id}_{\mathbb{Z}}$ and $d_{q+1} = 0$. -/
def intDegZeroScaleDiff (k : ℤ) : ∀ q : ℕ, ConstIntChain (q + 1) →ₗ[ℤ] ConstIntChain q
  | 0 => k • LinearMap.id
  | _ + 1 => 0

/-- `ChainComplex.intDegZeroScaleDiff k` is a square-zero differential in every degree. -/
lemma intDegZeroScaleDiff_comp_eq_zero (k : ℤ) (q : ℕ) :
    (intDegZeroScaleDiff k q).comp (intDegZeroScaleDiff k (q + 1)) = 0 := by
  cases q <;> ext <;> simp [intDegZeroScaleDiff]

/-- Nonzero twisting map family over $\mathbb{Z}$ with $\theta_0 = \mathrm{id}_{\mathbb{Z}}$ and
$\theta_{q+1} = 0$. -/
def intDegZeroIdTwist : ∀ q : ℕ, ConstIntChain (q + 1) →ₗ[ℤ] ConstIntChain q
  | 0 => LinearMap.id
  | _ + 1 => 0

/-- `intDegZeroIdTwist` satisfies `IsTwistedPrismMap` against `intDegZeroScaleDiff 2` and `0`. -/
theorem isTwistedPrismMap_intDegZeroIdTwist :
    IsTwistedPrismMap (intDegZeroScaleDiff 2) (intDegZeroScaleDiff 0) intDegZeroIdTwist := by
  intro q
  cases q <;> ext <;> simp [intDegZeroScaleDiff, intDegZeroIdTwist]

/-- Positive non-vacuity witness over $\mathbb{Z}$: a nontrivial twisting map ($\theta_0 \ne 0$)
between nontrivial chain complexes over $\mathbb{Z}$ satisfies `IsTwistedPrismMap`, makes
$d^{\mathrm{CTM}} \circ d^{\mathrm{CTM}} = 0$, and produces a nontrivial degree-$0$ homology module
$H_0(\mathrm{CTM}) \simeq_{\mathbb{Z}} H_0(C^\Sigma) \simeq_{\mathbb{Z}} \mathbb{Z}/2\mathbb{Z}$
independent of the $3$-torsion in $D$. -/
theorem exists_int_twistedPrism_nontrivial_witness :
    ∃ (dB dK dD θ : ∀ q : ℕ, ConstIntChain (q + 1) →ₗ[ℤ] ConstIntChain q),
      θ 0 ≠ 0 ∧
      IsTwistedPrismMap dB dK θ ∧
      (∀ q, (closedTropModDiff dB dK dD θ q).comp (closedTropModDiff dB dK dD θ (q + 1)) = 0) ∧
      Nontrivial (ChainHomologyModule (closedTropModDiff dB dK dD θ) 0) := by
  refine ⟨intDegZeroScaleDiff 2, intDegZeroScaleDiff 0, intDegZeroScaleDiff 3,
    intDegZeroIdTwist, ?_, isTwistedPrismMap_intDegZeroIdTwist, ?_, ?_⟩
  · intro h0
    have h1 : intDegZeroIdTwist 0 (1 : ℤ) = 0 := by rw [h0]; rfl
    exact one_ne_zero h1
  · exact (forall_closedTropModDiff_comp_eq_zero_iff
      (intDegZeroScaleDiff_comp_eq_zero 2)
      (intDegZeroScaleDiff_comp_eq_zero 0)
      (intDegZeroScaleDiff_comp_eq_zero 3) intDegZeroIdTwist).mpr
      isTwistedPrismMap_intDegZeroIdTwist
  · let e := (closedTropModChainHomologyEquiv (intDegZeroScaleDiff 3)
      isTwistedPrismMap_intDegZeroIdTwist 0).trans
      (chainHomologyModuleZeroEquiv (intDegZeroScaleDiff 2))
    refine e.toEquiv.nontrivial_congr.mpr ?_
    refine ⟨Submodule.Quotient.mk (0 : ℤ), Submodule.Quotient.mk (1 : ℤ), ?_⟩
    intro heq
    rw [Submodule.Quotient.eq, LinearMap.mem_range] at heq
    rcases heq with ⟨y, hy⟩
    change (2 : ℤ) * y = 0 - 1 at hy
    omega

/-- Concrete $\mathbb{N}$-graded differential on `ConstIntChain` with $d_1 =
\mathrm{id}_{\mathbb{Z}}$ and $d_q = 0$ for $q \ne 1$. -/
def intDegOneIdDiff : ∀ q : ℕ, ConstIntChain (q + 1) →ₗ[ℤ] ConstIntChain q
  | 1 => LinearMap.id
  | 0 => 0
  | _ + 2 => 0

/-- `ChainComplex.intDegOneIdDiff` is a square-zero differential in every degree. -/
lemma intDegOneIdDiff_comp_eq_zero (q : ℕ) :
    (intDegOneIdDiff q).comp (intDegOneIdDiff (q + 1)) = 0 := by
  rcases q with _ | _ | q <;> ext <;> simp [intDegOneIdDiff]

/-- Negative non-tautology witness over $\mathbb{Z}$: genuine square-zero chain complexes over
$\mathbb{Z}$ together with a nonzero map $\theta_0 = \mathrm{id}_{\mathbb{Z}}$ violating
`IsTwistedPrismMap`, for which $d_0^{\mathrm{CTM}} \circ d_1^{\mathrm{CTM}} \ne 0$. -/
theorem exists_int_not_isTwistedPrismMap_witness :
    ∃ (dB dK dD θ : ∀ q : ℕ, ConstIntChain (q + 1) →ₗ[ℤ] ConstIntChain q),
      (∀ q, (dB q).comp (dB (q + 1)) = 0) ∧
      (∀ q, (dK q).comp (dK (q + 1)) = 0) ∧
      (∀ q, (dD q).comp (dD (q + 1)) = 0) ∧
      ¬ IsTwistedPrismMap dB dK θ ∧
      (closedTropModDiff dB dK dD θ 0).comp (closedTropModDiff dB dK dD θ 1) ≠ 0 := by
  refine ⟨intDegOneIdDiff, intDegZeroScaleDiff 0, intDegZeroScaleDiff 0, intDegZeroIdTwist,
    intDegOneIdDiff_comp_eq_zero, intDegZeroScaleDiff_comp_eq_zero 0,
    intDegZeroScaleDiff_comp_eq_zero 0, ?_, ?_⟩
  · intro hθ
    have h0 := LinearMap.congr_fun (hθ 0) (1 : ℤ)
    simp [intDegOneIdDiff, intDegZeroScaleDiff, intDegZeroIdTwist] at h0
  · intro hcomp
    have hθ0 := (closedTropModDiff_comp_eq_zero_iff
      intDegOneIdDiff_comp_eq_zero (intDegZeroScaleDiff_comp_eq_zero 0)
      (intDegZeroScaleDiff_comp_eq_zero 0) intDegZeroIdTwist 0).mp hcomp
    have h1 := LinearMap.congr_fun hθ0 (1 : ℤ)
    simp [intDegOneIdDiff, intDegZeroScaleDiff, intDegZeroIdTwist] at h1

end IntWitnesses

end ChainComplex
