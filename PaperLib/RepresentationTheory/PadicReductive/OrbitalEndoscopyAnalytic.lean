module

public import PaperLib.NumberTheory.LanglandsTrace.NgoEndoscopyCorollaries
public import PaperLib.RepresentationTheory.LocallyAnalytic.Defs.PartiallyAnalytic
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import PaperLib.RepresentationTheory.ReductiveGroup.TorusDecomposition
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Product
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Transform

import TauCeti.NumberTheory.Padics.Measure.Moments

/-!
# Bruhat–Schwartz Spaces, Orbital Integrals, Endoscopic Transfer, and `p`-Adic Distribution Algebras

Formalizes the Bruhat–Schwartz space $C_c^\infty(G, R)$ of locally constant compactly supported test
functions and its smooth regular representation, Weyl-normalized and Arthur-weighted orbital
integrals, biorthogonal Shalika germ extraction and uniqueness, the Langlands–Shelstad relative and
unramified transfer factor cocycle calculus with unconditional cocommutative and
$\mathrm{SL}_2(\mathbb{Q}_3)$ endoscopic orbital witnesses, and Schneider–Teitelbaum locally
$\mathbb{Q}_p$-analytic distribution algebras $D(\mathbb{Z}_p, K)$ under standard Lean axioms:

1. **Bruhat–Schwartz test spaces $C_c^\infty(G, R)$ and smooth regular representations**:
   `Representation.BruhatSchwartz G R` with `AddCommGroup` and `Module` structures, compact-clopen
   and compact-open-subgroup indicators (`ofCompactClopen`, `ofCompactOpenSubgroup`), left and right
   translations, `rightRegularRep`, and smoothness `(rightRegularRep G R).IsSmooth` for every
   non-archimedean topological group (`[NonarchimedeanGroup G]`).
2. **Normalized and weighted orbital integrals and Shalika germ uniqueness**:
   Embedding `AutomorphicForm.sphericalHeckeToBruhatSchwartz`, Harish-Chandra Weyl-discriminant
   normalized orbital, $\kappa$-orbital, and stable orbital integrals (`normalizedOrbitalIntegral`,
   `normalizedKappaOrbitalIntegral`, `normalizedStableOrbitalIntegral`), Arthur weighted orbital
   integrals (`weightedOrbitalIntegral`), and biorthogonal extraction and neighborhood uniqueness of
   Shalika germs on $C_c^\infty(G, R)$.
3. **Langlands–Shelstad transfer factor cocycles and endoscopic orbital transfer**:
   Canonical relative transfer factors `AutomorphicForm.relativeTransferFactor` satisfying
   reflexivity, symmetry, the 2-step cocycle law, and unit-circle norm, Weyl-scaled unramified
   transfer factors `AutomorphicForm.unramifiedTransferFactor`, unconditional cocommutative
   Bruhat–Schwartz transfer, and elliptic $\mathrm{SL}_2(\mathbb{Q}_3)$ $\kappa$-orbital vs. stable
   orbital separation.
4. **Schneider–Teitelbaum locally $\mathbb{Q}_p$-analytic distribution algebras
   $D(\mathbb{Z}_p, K)$**:
   Open-disc power series $K$-subalgebra `PowerSeries.OnOpenDisc.subalgebra`, the commutative
   integral domain $K$-algebra `Representation.PadicDistributionAlgebra p K`, the Amice $K$-algebra
   isomorphism `amiceAlgEquiv`, Fréchet stage seminorms with exact submultiplicativity
   `stageSeminorm_mul_le`, Dirac evaluation elements `dirac`, injective measure embedding
   `ofMeasure` with strict containment witnessed by the infinitesimal Lie generator
   `infinitesimalLog`, and module-level locally analytic Lie actions.

## Main declarations

* `Representation.BruhatSchwartz`, `Representation.BruhatSchwartz.ofCompactClopen`,
  `Representation.BruhatSchwartz.ofCompactOpenSubgroup`,
  `Representation.BruhatSchwartz.leftTranslate`, `Representation.BruhatSchwartz.rightTranslate`,
  `Representation.BruhatSchwartz.rightRegularRep`,
  `Representation.BruhatSchwartz.isSmooth_rightRegularRep`.
* `Representation.BruhatSchwartz.shalikaGerm_eq_of_biorthogonal`,
  `Representation.BruhatSchwartz.shalikaGerm_eventuallyEq_of_biorthogonal`,
  `AutomorphicForm.sphericalHeckeToBruhatSchwartz`, `AutomorphicForm.normalizedOrbitalIntegral`,
  `AutomorphicForm.normalizedKappaOrbitalIntegral`,
  `AutomorphicForm.normalizedStableOrbitalIntegral`, `AutomorphicForm.weightedOrbitalIntegral`.
* `AutomorphicForm.relativeTransferFactor`, `AutomorphicForm.relativeTransferFactor_cocycle`,
  `AutomorphicForm.unramifiedTransferFactor`, `AutomorphicForm.norm_unramifiedTransferFactor`,
  `AutomorphicForm.normalizedStableOrbitalIntegral_bruhatSchwartz_cocomm`,
  `AutomorphicForm.sl2Elliptic_kappa_ne_stable_witness`.
* `PowerSeries.OnOpenDisc.subalgebra`, `Representation.PadicDistributionAlgebra`,
  `Representation.PadicDistributionAlgebra.amiceAlgEquiv`,
  `Representation.PadicDistributionAlgebra.stageSeminorm_mul_le`,
  `Representation.PadicDistributionAlgebra.dirac`,
  `Representation.PadicDistributionAlgebra.ofMeasure`,
  `Representation.PadicDistributionAlgebra.infinitesimalLog_notMem_range_ofMeasure`,
  `Representation.PadicDistributionAlgebra.toPartiallyAnalytic`.
-/

public section

open Filter MeasureTheory Topology ValuativeRel
open scoped BigOperators Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Bruhat–Schwartz Space `C_c^∞(G, R)`, Smoothness, and Shalika Germ Uniqueness -/

namespace Representation

/-- The **Bruhat–Schwartz space** $C_c^\infty(G, R)$ of locally constant, compactly supported
functions on a topological space $G$ with values in $R$. -/
structure BruhatSchwartz (G R : Type*) [TopologicalSpace G] [Zero R] where
  /-- Underlying function $G \to R$. -/
  toFun : G → R
  /-- Local constancy of `toFun`. -/
  isLocallyConstant' : IsLocallyConstant toFun
  /-- Compact topological support of `toFun`. -/
  hasCompactSupport' : HasCompactSupport toFun

namespace BruhatSchwartz

section BasicAPI

variable {G R : Type*} [TopologicalSpace G]

instance instFunLike [Zero R] : FunLike (BruhatSchwartz G R) G R where
  coe := BruhatSchwartz.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext [Zero R] {f g : BruhatSchwartz G R} (h : ∀ x : G, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every Bruhat–Schwartz function is locally constant. -/
theorem isLocallyConstant [Zero R] (f : BruhatSchwartz G R) : IsLocallyConstant (f : G → R) :=
  f.isLocallyConstant'

/-- Every Bruhat–Schwartz function has compact support. -/
theorem hasCompactSupport [Zero R] (f : BruhatSchwartz G R) : HasCompactSupport (f : G → R) :=
  f.hasCompactSupport'

/-- Every Bruhat–Schwartz function is continuous into any topological target `R`. -/
theorem continuous [Zero R] [TopologicalSpace R] (f : BruhatSchwartz G R) :
    Continuous (f : G → R) :=
  f.isLocallyConstant.continuous

instance instZero [Zero R] : Zero (BruhatSchwartz G R) where
  zero := ⟨0, IsLocallyConstant.const 0, HasCompactSupport.zero⟩

@[simp]
theorem coe_zero [Zero R] : ((0 : BruhatSchwartz G R) : G → R) = 0 := rfl

@[simp]
theorem zero_apply [Zero R] (x : G) : (0 : BruhatSchwartz G R) x = 0 := rfl

instance instAdd [AddZeroClass R] : Add (BruhatSchwartz G R) where
  add f g :=
    { toFun := f + g
      isLocallyConstant' := (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦
        (((IsLocallyConstant.iff_eventually_eq _).mp f.isLocallyConstant x).and
          ((IsLocallyConstant.iff_eventually_eq _).mp g.isLocallyConstant x)).mono
          fun _ ⟨hf, hg⟩ ↦ congrArg₂ (· + ·) hf hg
      hasCompactSupport' := f.hasCompactSupport.add g.hasCompactSupport }

@[simp]
theorem coe_add [AddZeroClass R] (f g : BruhatSchwartz G R) :
    ((f + g : BruhatSchwartz G R) : G → R) = (f : G → R) + (g : G → R) := rfl

@[simp]
theorem add_apply [AddZeroClass R] (f g : BruhatSchwartz G R) (x : G) :
    (f + g) x = f x + g x := rfl

instance instNeg [AddGroup R] : Neg (BruhatSchwartz G R) where
  neg f :=
    { toFun := -f
      isLocallyConstant' := (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦
        ((IsLocallyConstant.iff_eventually_eq _).mp f.isLocallyConstant x).mono
          fun _ hf ↦ congrArg Neg.neg hf
      hasCompactSupport' := f.hasCompactSupport.neg }

@[simp]
theorem coe_neg [AddGroup R] (f : BruhatSchwartz G R) :
    ((-f : BruhatSchwartz G R) : G → R) = -(f : G → R) := rfl

@[simp]
theorem neg_apply [AddGroup R] (f : BruhatSchwartz G R) (x : G) : (-f) x = -f x := rfl

instance instSub [AddGroup R] : Sub (BruhatSchwartz G R) where
  sub f g :=
    { toFun := f - g
      isLocallyConstant' := (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦
        (((IsLocallyConstant.iff_eventually_eq _).mp f.isLocallyConstant x).and
          ((IsLocallyConstant.iff_eventually_eq _).mp g.isLocallyConstant x)).mono
          fun _ ⟨hf, hg⟩ ↦ congrArg₂ (· - ·) hf hg
      hasCompactSupport' := f.hasCompactSupport.sub g.hasCompactSupport }

@[simp]
theorem coe_sub [AddGroup R] (f g : BruhatSchwartz G R) :
    ((f - g : BruhatSchwartz G R) : G → R) = (f : G → R) - (g : G → R) := rfl

@[simp]
theorem sub_apply [AddGroup R] (f g : BruhatSchwartz G R) (x : G) :
    (f - g) x = f x - g x := rfl

instance instSMul {S : Type*} [Zero R] [SMulZeroClass S R] : SMul S (BruhatSchwartz G R) where
  smul c f :=
    { toFun := c • (f : G → R)
      isLocallyConstant' := (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦
        ((IsLocallyConstant.iff_eventually_eq _).mp f.isLocallyConstant x).mono
          fun _ hf ↦ congrArg (c • ·) hf
      hasCompactSupport' := f.hasCompactSupport.smul_left }

@[simp]
theorem coe_smul {S : Type*} [Zero R] [SMulZeroClass S R] (c : S) (f : BruhatSchwartz G R) :
    ((c • f : BruhatSchwartz G R) : G → R) = c • (f : G → R) := rfl

@[simp]
theorem smul_apply {S : Type*} [Zero R] [SMulZeroClass S R] (c : S) (f : BruhatSchwartz G R)
    (x : G) : (c • f) x = c • f x := rfl

instance instAddCommGroup [AddCommGroup R] : AddCommGroup (BruhatSchwartz G R) :=
  Function.Injective.addCommGroup (fun f : BruhatSchwartz G R ↦ (f : G → R)) DFunLike.coe_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {S : Type*} [Semiring S] [AddCommGroup R] [Module S R] :
    Module S (BruhatSchwartz G R) :=
  Function.Injective.module S ⟨⟨fun f : BruhatSchwartz G R ↦ (f : G → R), rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective fun _ _ ↦ rfl

/-- Indicator Bruhat–Schwartz function $c \cdot \mathbf{1}_U$ of a compact clopen subset
$U \subseteq G$. -/
@[expose] noncomputable def ofCompactClopen [Zero R] {U : Set G} (hUo : IsOpen U) (hUc : IsClosed U)
    (hUk : IsCompact U) (c : R) : BruhatSchwartz G R where
  toFun := U.indicator fun _ ↦ c
  isLocallyConstant' := (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ by
    by_cases hx : x ∈ U
    · exact Filter.Eventually.mono (hUo.mem_nhds hx) fun y hy ↦ by
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
    · exact Filter.Eventually.mono (hUc.isOpen_compl.mem_nhds hx) fun y hy ↦ by
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
  hasCompactSupport' :=
    hUk.of_isClosed_subset (isClosed_tsupport _)
      (hUc.closure_subset_iff.mpr Set.support_indicator_subset)

@[simp]
theorem ofCompactClopen_apply_of_mem [Zero R] {U : Set G} (hUo : IsOpen U) (hUc : IsClosed U)
    (hUk : IsCompact U) (c : R) {x : G} (hx : x ∈ U) :
    ofCompactClopen hUo hUc hUk c x = c :=
  Set.indicator_of_mem hx (fun _ ↦ c)

@[simp]
theorem ofCompactClopen_apply_of_notMem [Zero R] {U : Set G} (hUo : IsOpen U) (hUc : IsClosed U)
    (hUk : IsCompact U) (c : R) {x : G} (hx : x ∉ U) :
    ofCompactClopen hUo hUc hUk c x = 0 :=
  Set.indicator_of_notMem hx (fun _ ↦ c)

end BasicAPI

section GroupActionsAndSmoothness

variable {G R : Type*} [Group G] [TopologicalSpace G]

/-- Indicator Bruhat–Schwartz function $c \cdot \mathbf{1}_K$ of a compact open subgroup
$K \le G$ (every open subgroup of a topological group is automatically closed). -/
@[expose] noncomputable def ofCompactOpenSubgroup [IsTopologicalGroup G] [Zero R]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (c : R) : BruhatSchwartz G R :=
  ofCompactClopen K.isOpen K.isClosed hK c

@[simp]
theorem ofCompactOpenSubgroup_apply_one [IsTopologicalGroup G] [Zero R]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (c : R) :
    ofCompactOpenSubgroup K hK c 1 = c :=
  ofCompactClopen_apply_of_mem K.isOpen K.isClosed hK c K.one_mem

/-- Left-translation linear operator $(L_g f)(x) = f(g^{-1} x)$ on $C_c^\infty(G, M)$. -/
@[expose] def leftTranslate [IsTopologicalGroup G] [Semiring R] {M : Type*} [AddCommGroup M]
    [Module R M] (g : G) : BruhatSchwartz G M →ₗ[R] BruhatSchwartz G M where
  toFun f :=
    { toFun := fun x ↦ f (g⁻¹ * x)
      isLocallyConstant' := f.isLocallyConstant.comp_continuous (continuous_const_mul g⁻¹)
      hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g⁻¹) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem leftTranslate_apply [IsTopologicalGroup G] [Semiring R] {M : Type*} [AddCommGroup M]
    [Module R M] (g : G) (f : BruhatSchwartz G M) (x : G) :
    leftTranslate (R := R) g f x = f (g⁻¹ * x) := rfl

/-- Right-translation linear operator $(R_g f)(x) = f(x g)$ on $C_c^\infty(G, M)$. -/
@[expose] def rightTranslate [IsTopologicalGroup G] [Semiring R] {M : Type*} [AddCommGroup M]
    [Module R M] (g : G) : BruhatSchwartz G M →ₗ[R] BruhatSchwartz G M where
  toFun f :=
    { toFun := fun x ↦ f (x * g)
      isLocallyConstant' := f.isLocallyConstant.comp_continuous (continuous_mul_const g)
      hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight g) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem rightTranslate_apply [IsTopologicalGroup G] [Semiring R] {M : Type*} [AddCommGroup M]
    [Module R M] (g : G) (f : BruhatSchwartz G M) (x : G) :
    rightTranslate (R := R) g f x = f (x * g) := rfl

end GroupActionsAndSmoothness

section RegularRepresentation

variable (G R : Type*) [Group G] [TopologicalSpace G] [CommRing R]

/-- The **right regular representation** of $G$ on $C_c^\infty(G, R)$ via
$(g \cdot f)(x) = f(x g)$. -/
@[expose] def rightRegularRep [IsTopologicalGroup G] :
    Representation R G (BruhatSchwartz G R) where
  toFun g := rightTranslate (R := R) g
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by ext f x; simp [mul_assoc]

variable {G R} in
@[simp]
theorem rightRegularRep_apply [IsTopologicalGroup G] (g : G) (f : BruhatSchwartz G R) (x : G) :
    rightRegularRep G R g f x = f (x * g) := rfl

/-- **Smoothness of $C_c^\infty(G, R)$**: on any non-archimedean topological group $G$
(`[NonarchimedeanGroup G]`), the right regular representation on `BruhatSchwartz G R` is smooth
(`IsSmooth`). -/
theorem isSmooth_rightRegularRep [NonarchimedeanGroup G] :
    (rightRegularRep G R).IsSmooth := by
  rw [Representation.isSmooth_iff]
  intro f
  classical
  have hloc : ∀ x : G, ∃ (W U : Set G), IsOpen W ∧ x ∈ W ∧ U ∈ 𝓝 (1 : G) ∧
      ∀ w ∈ W, ∀ u ∈ U, f (w * u) = f x := fun x ↦ by
    let V : Set G := (f : G → R) ⁻¹' {f x}
    have hVo : IsOpen V := f.isLocallyConstant {f x}
    have hxV : (x, (1 : G)) ∈ (fun p : G × G ↦ p.1 * p.2) ⁻¹' V := by simp [V]
    obtain ⟨W, U, hWo, hUo, hxW, h1U, hWU⟩ :=
      isOpen_prod_iff.mp (hVo.preimage continuous_mul) x 1 hxV
    exact ⟨W, U, hWo, hxW, hUo.mem_nhds h1U,
      fun w hw u hu ↦ hWU (Set.mk_mem_prod hw hu)⟩
  choose W U hWo hxW hU1 hWU using hloc
  obtain ⟨S, hScov⟩ := f.hasCompactSupport.elim_finite_subcover W hWo
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxW x⟩
  have hInter : (⋂ x ∈ S, U x) ∈ 𝓝 (1 : G) :=
    (Filter.biInter_finset_mem S).mpr fun x _ ↦ hU1 x
  obtain ⟨K, hKsub⟩ := NonarchimedeanGroup.is_nonarchimedean _ hInter
  refine ⟨K, fun k hk ↦ ext fun y ↦ ?_⟩
  by_cases hy : ∃ x ∈ S, y ∈ W x * (K : Set G)
  · obtain ⟨x, hxS, w, hw, k₀, hk₀, rfl⟩ := hy
    have hk₀U : (k₀ : G) ∈ U x := Set.mem_iInter₂.mp (hKsub hk₀) x hxS
    have hk₀kU : k₀ * k ∈ U x := Set.mem_iInter₂.mp (hKsub (K.mul_mem hk₀ hk)) x hxS
    rw [rightRegularRep_apply, mul_assoc, hWU x w hw (k₀ * k) hk₀kU, hWU x w hw k₀ hk₀U]
  · push Not at hy
    have hy_not_supp : y ∉ tsupport (f : G → R) := fun hys ↦ by
      obtain ⟨x, hxS, hyW⟩ := Set.mem_iUnion₂.mp (hScov hys)
      exact hy x hxS ⟨y, hyW, 1, K.one_mem, mul_one y⟩
    have hyk_not_supp : y * k ∉ tsupport (f : G → R) := fun hyks ↦ by
      obtain ⟨x, hxS, hykW⟩ := Set.mem_iUnion₂.mp (hScov hyks)
      exact hy x hxS ⟨y * k, hykW, k⁻¹, K.inv_mem hk, by group⟩
    rw [rightRegularRep_apply, image_eq_zero_of_notMem_tsupport hyk_not_supp,
      image_eq_zero_of_notMem_tsupport hy_not_supp]

end RegularRepresentation

section ShalikaGermExtraction

/-- **Biorthogonal Shalika germ extraction**: if a regular orbital functional $O_\gamma$ expands as
$\sum_{u \in I} \Gamma_u(\gamma) \, \mu_u(f)$ for a biorthogonal pair $(\mu_u, f_0)$ satisfying
$\mu_u(f_0) = \delta_{u, u_0}$, then $\Gamma_{u_0}(\gamma) = O_\gamma(f_0)$. -/
theorem shalikaGerm_eq_of_biorthogonal {G ι R : Type*} [TopologicalSpace G] [CommRing R]
    [DecidableEq ι] {I : Finset ι} {u₀ : ι} (hu₀ : u₀ ∈ I)
    (O_reg : BruhatSchwartz G R →ₗ[R] R)
    (μ_unip : ι → (BruhatSchwartz G R →ₗ[R] R))
    (Γ : ι → R) (f₀ : BruhatSchwartz G R)
    (hexp : O_reg f₀ = ∑ u ∈ I, Γ u * μ_unip u f₀)
    (hbio : ∀ u ∈ I, μ_unip u f₀ = if u = u₀ then 1 else 0) :
    Γ u₀ = O_reg f₀ := by
  rw [hexp, Finset.sum_eq_single u₀]
  · simp [hbio u₀ hu₀]
  · intro u hu hne
    simp [hbio u hu, hne]
  · intro h; exact absurd hu₀ h

/-- **Neighborhood uniqueness of Shalika germs**: if two germ families $\Gamma_1, \Gamma_2 \colon
\iota \to S \to R$ both expand a family of orbital functionals $O_\gamma$ along a filter $l$
against unipotent distributions $(\mu_u)_{u \in I}$ admitting a dual Bruhat–Schwartz test function
$f_0$ at $u_0 \in I$, then $\Gamma_1(u_0) =ᶠ[l] \Gamma_2(u_0)$. -/
theorem shalikaGerm_eventuallyEq_of_biorthogonal {G S ι R : Type*} [TopologicalSpace G]
    [CommRing R] [DecidableEq ι] {l : Filter S} {I : Finset ι} {u₀ : ι} (hu₀ : u₀ ∈ I)
    (O_reg : S → (BruhatSchwartz G R →ₗ[R] R))
    (μ_unip : ι → (BruhatSchwartz G R →ₗ[R] R))
    (Γ₁ Γ₂ : ι → S → R) (f₀ : BruhatSchwartz G R)
    (hbio : ∀ u ∈ I, μ_unip u f₀ = if u = u₀ then 1 else 0)
    (h₁ : ∀ᶠ γ in l, O_reg γ f₀ = ∑ u ∈ I, Γ₁ u γ * μ_unip u f₀)
    (h₂ : ∀ᶠ γ in l, O_reg γ f₀ = ∑ u ∈ I, Γ₂ u γ * μ_unip u f₀) :
    Γ₁ u₀ =ᶠ[l] Γ₂ u₀ := by
  filter_upwards [h₁, h₂] with γ hγ₁ hγ₂
  have e₁ := shalikaGerm_eq_of_biorthogonal hu₀ (O_reg γ) μ_unip (fun u ↦ Γ₁ u γ) f₀ hγ₁ hbio
  have e₂ := shalikaGerm_eq_of_biorthogonal hu₀ (O_reg γ) μ_unip (fun u ↦ Γ₂ u γ) f₀ hγ₂ hbio
  exact e₁.trans e₂.symm

end ShalikaGermExtraction

end BruhatSchwartz

end Representation

/-! ### 2. Normalized & Weighted Orbital Integrals and Langlands–Shelstad Transfer Factors -/

namespace AutomorphicForm

section NormalizedAndWeightedOrbitalIntegrals

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])

/-- Canonical $\mathbb{C}$-linear embedding of the spherical Hecke algebra
$\mathcal{H}(G(F), G(\mathcal{O}_F))$ into `Representation.BruhatSchwartz (LocalPoints F G) ℂ`. -/
@[expose] def sphericalHeckeToBruhatSchwartz [IsNonarchimedeanLocalField F] :
    SphericalHeckeAlgebra F G →ₗ[ℂ] Representation.BruhatSchwartz (LocalPoints F G) ℂ where
  toFun f :=
    { toFun := f
      isLocallyConstant' := f.isSphericalHeckeFun.2.isLocallyConstant
      hasCompactSupport' := f.isSphericalHeckeFun.1 }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem sphericalHeckeToBruhatSchwartz_apply [IsNonarchimedeanLocalField F]
    (f : SphericalHeckeAlgebra F G) (g : LocalPoints F G) :
    sphericalHeckeToBruhatSchwartz F G f g = f g := rfl

/-- **Harish-Chandra Weyl-normalized orbital integral**
$I_\gamma(f, \mu) = |D_G(\gamma)|_F^{1/2} \, O_\gamma(f, \mu)$. -/
@[expose] noncomputable def normalizedOrbitalIntegral [IsNonarchimedeanLocalField F]
    (γ : LocalPoints F G) (f : LocalPoints F G → ℂ) (μ : OrbitMeasure F G γ) : ℂ :=
  (weylDiscriminantFactor F G γ : ℂ) * orbitalIntegral F G γ f μ

theorem normalizedOrbitalIntegral_def [IsNonarchimedeanLocalField F] (γ : LocalPoints F G)
    (f : LocalPoints F G → ℂ) (μ : OrbitMeasure F G γ) :
    normalizedOrbitalIntegral F G γ f μ =
      (weylDiscriminantFactor F G γ : ℂ) * orbitalIntegral F G γ f μ := rfl

/-- **Weyl-normalized $\kappa$-orbital integral**
$I_\gamma^\kappa(f, \mu) = |D_G(\gamma)|_F^{1/2} \, O_\gamma^\kappa(f, \mu)$. -/
@[expose] noncomputable def normalizedKappaOrbitalIntegral [IsNonarchimedeanLocalField F]
    (γ : LocalPoints F G) (κ : StableConjClassQuot F G γ → ℂ) (f : LocalPoints F G → ℂ)
    (μ : OrbitMeasureFamily F G γ) : ℂ :=
  (weylDiscriminantFactor F G γ : ℂ) * kappaOrbitalIntegral F G γ κ f μ

theorem normalizedKappaOrbitalIntegral_def [IsNonarchimedeanLocalField F] (γ : LocalPoints F G)
    (κ : StableConjClassQuot F G γ → ℂ) (f : LocalPoints F G → ℂ)
    (μ : OrbitMeasureFamily F G γ) :
    normalizedKappaOrbitalIntegral F G γ κ f μ =
      (weylDiscriminantFactor F G γ : ℂ) * kappaOrbitalIntegral F G γ κ f μ := rfl

/-- **Weyl-normalized stable orbital integral**
$SI_\gamma(f, \mu) = |D_G(\gamma)|_F^{1/2} \, SO_\gamma(f, \mu)$. -/
@[expose] noncomputable def normalizedStableOrbitalIntegral [IsNonarchimedeanLocalField F]
    (γ : LocalPoints F G) (f : LocalPoints F G → ℂ) (μ : OrbitMeasureFamily F G γ) : ℂ :=
  (weylDiscriminantFactor F G γ : ℂ) * stableOrbitalIntegral F G γ f μ

theorem normalizedStableOrbitalIntegral_def [IsNonarchimedeanLocalField F] (γ : LocalPoints F G)
    (f : LocalPoints F G → ℂ) (μ : OrbitMeasureFamily F G γ) :
    normalizedStableOrbitalIntegral F G γ f μ =
      (weylDiscriminantFactor F G γ : ℂ) * stableOrbitalIntegral F G γ f μ := rfl

/-- **Arthur weighted orbital integral**
$J_M(\gamma, w, f, \mu) = \int_{G_\gamma(F) \backslash G(F)} w(q) \, f(g^{-1} \gamma g) \,
\mathrm{d}\mu(q)$ against a weight function $w$ on the right-coset orbit quotient. -/
@[expose] noncomputable def weightedOrbitalIntegral (γ : LocalPoints F G)
    (w : Quotient (QuotientGroup.rightRel (centralizerSubgroup F G γ)) → ℂ)
    (f : LocalPoints F G → ℂ) (μ : OrbitMeasure F G γ) : ℂ :=
  @MeasureTheory.integral _ ℂ _ _ (borel _) μ (fun q ↦ w q * f (conjOrbEval F G γ q))

theorem weightedOrbitalIntegral_def (γ : LocalPoints F G)
    (w : Quotient (QuotientGroup.rightRel (centralizerSubgroup F G γ)) → ℂ)
    (f : LocalPoints F G → ℂ) (μ : OrbitMeasure F G γ) :
    weightedOrbitalIntegral F G γ w f μ =
      @MeasureTheory.integral _ ℂ _ _ (borel _) μ (fun q ↦ w q * f (conjOrbEval F G γ q)) := rfl

/-- At constant weight $w = 1$, `weightedOrbitalIntegral` reduces to `orbitalIntegral`. -/
@[simp]
theorem weightedOrbitalIntegral_one_weight (γ : LocalPoints F G) (f : LocalPoints F G → ℂ)
    (μ : OrbitMeasure F G γ) :
    weightedOrbitalIntegral F G γ (fun _ ↦ 1) f μ = orbitalIntegral F G γ f μ := by
  simp [weightedOrbitalIntegral_def, orbitalIntegral_def]

/-- Scalar linearity of `weightedOrbitalIntegral` in the weight function $w$. -/
theorem weightedOrbitalIntegral_smul_weight (γ : LocalPoints F G) (c : ℂ)
    (w : Quotient (QuotientGroup.rightRel (centralizerSubgroup F G γ)) → ℂ)
    (f : LocalPoints F G → ℂ) (μ : OrbitMeasure F G γ) :
    weightedOrbitalIntegral F G γ (c • w) f μ = c * weightedOrbitalIntegral F G γ w f μ := by
  let _ : MeasurableSpace (Quotient (QuotientGroup.rightRel (centralizerSubgroup F G γ))) :=
    borel _
  simpa [weightedOrbitalIntegral_def, Pi.smul_apply, smul_eq_mul, mul_assoc] using
    integral_smul c (fun q ↦ w q * f (conjOrbEval F G γ q)) (μ := μ)

/-- Vanishing of `weightedOrbitalIntegral` when $f$ vanishes on the rational conjugacy orbit. -/
theorem weightedOrbitalIntegral_eq_zero_of_disjoint (γ : LocalPoints F G)
    (w : Quotient (QuotientGroup.rightRel (centralizerSubgroup F G γ)) → ℂ)
    (f : LocalPoints F G → ℂ) (μ : OrbitMeasure F G γ)
    (h : ∀ g : LocalPoints F G, f (g⁻¹ * γ * g) = 0) :
    weightedOrbitalIntegral F G γ w f μ = 0 := by
  let _ : MeasurableSpace (Quotient (QuotientGroup.rightRel (centralizerSubgroup F G γ))) :=
    borel _
  rw [weightedOrbitalIntegral_def, show (fun q ↦ w q * f (conjOrbEval F G γ q)) = 0 from
    funext fun q ↦ Quotient.inductionOn q fun g ↦ by
      change w _ * f (conjOrbEval F G γ
        (Quotient.mk (QuotientGroup.rightRel (centralizerSubgroup F G γ)) g)) = 0
      rw [conjOrbEval_mk, h g, mul_zero]]
  exact integral_zero _ _

/-- On any cocommutative affine group scheme (such as an unramified algebraic torus), the
Weyl-normalized stable orbital integral of any Bruhat–Schwartz test function $f$ against a
probability orbit measure evaluates directly to $f(\gamma)$. -/
theorem normalizedStableOrbitalIntegral_bruhatSchwartz_cocomm [IsNonarchimedeanLocalField F]
    [Coalgebra.IsCocomm 𝒪[F] G.obj] (γ : LocalPoints F G)
    (f : Representation.BruhatSchwartz (LocalPoints F G) ℂ)
    (μ : OrbitMeasureFamily F G γ) (hμ : μ (stableConjBasepoint F G γ) Set.univ = 1) :
    normalizedStableOrbitalIntegral F G γ f μ = f γ := by
  rw [normalizedStableOrbitalIntegral_def,
    weylDiscriminantFactor_eq_one_of_weylDiscriminant_eq_one F G
      (weylDiscriminant_eq_one_of_isCocomm F G γ),
    Complex.ofReal_one, one_mul, stableOrbitalIntegral_eq_apply_of_isCocomm F G γ f μ hμ]

end NormalizedAndWeightedOrbitalIntegrals

section LanglandsShelstadTransferFactors

open CategoryTheory TauCeti

variable (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} 𝒪[F]}
  (D : UnramifiedEndoscopicTorusDatum F G H) (hD : D.IsValid)
  (γ : LocalPoints F G)
  (hcent : CommHopfAlgCat.quotientPointsSubgroup (genericFiber F G).obj D.IG
    (CommAlgCat.of F (AlgebraicClosure F)) = Subgroup.centralizer {geomPointsInclusion F G γ})

/-- **Langlands–Shelstad relative transfer factor**
$\Delta_{\mathrm{rel}}(c_1, c_2) = \kappa_s(c_1) \, \kappa_s(c_2)^{-1}$ between two rational
conjugacy classes inside the stable conjugacy class of $\gamma \in G(F)$, built from the local
Tate–Nakayama endoscopic character `endoscopicKappa`. -/
@[expose] noncomputable def relativeTransferFactor (c₁ c₂ : StableConjClassQuot F G γ) : ℂ :=
  endoscopicKappa F D hD γ hcent c₁ * (endoscopicKappa F D hD γ hcent c₂)⁻¹

theorem relativeTransferFactor_def (c₁ c₂ : StableConjClassQuot F G γ) :
    relativeTransferFactor F D hD γ hcent c₁ c₂ =
      endoscopicKappa F D hD γ hcent c₁ * (endoscopicKappa F D hD γ hcent c₂)⁻¹ := rfl

/-- Reflexivity $\Delta_{\mathrm{rel}}(c, c) = 1$ of the relative transfer factor. -/
@[simp]
theorem relativeTransferFactor_self (c : StableConjClassQuot F G γ) :
    relativeTransferFactor F D hD γ hcent c c = 1 := by
  have hne : endoscopicKappa F D hD γ hcent c ≠ 0 := by
    intro h0
    have hn := norm_endoscopicKappa F D hD γ hcent c
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  exact mul_inv_cancel₀ hne

/-- Inversion symmetry $\Delta_{\mathrm{rel}}(c_2, c_1) = \Delta_{\mathrm{rel}}(c_1, c_2)^{-1}$. -/
theorem relativeTransferFactor_inv (c₁ c₂ : StableConjClassQuot F G γ) :
    relativeTransferFactor F D hD γ hcent c₂ c₁ =
      (relativeTransferFactor F D hD γ hcent c₁ c₂)⁻¹ := by
  rw [relativeTransferFactor_def, relativeTransferFactor_def, mul_inv, inv_inv, mul_comm]

/-- **Langlands–Shelstad 2-step cocycle identity**:
$\Delta_{\mathrm{rel}}(c_1, c_2) \cdot \Delta_{\mathrm{rel}}(c_2, c_3) =
\Delta_{\mathrm{rel}}(c_1, c_3)$. -/
theorem relativeTransferFactor_cocycle (c₁ c₂ c₃ : StableConjClassQuot F G γ) :
    relativeTransferFactor F D hD γ hcent c₁ c₂ *
      relativeTransferFactor F D hD γ hcent c₂ c₃ =
      relativeTransferFactor F D hD γ hcent c₁ c₃ := by
  have hne : endoscopicKappa F D hD γ hcent c₂ ≠ 0 := by
    intro h0
    have hn := norm_endoscopicKappa F D hD γ hcent c₂
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  rw [relativeTransferFactor_def, relativeTransferFactor_def, relativeTransferFactor_def,
    mul_assoc, ← mul_assoc _⁻¹ _, inv_mul_cancel₀ hne, one_mul]

/-- Every value of `relativeTransferFactor` lies on the complex unit circle. -/
@[simp]
theorem norm_relativeTransferFactor (c₁ c₂ : StableConjClassQuot F G γ) :
    ‖relativeTransferFactor F D hD γ hcent c₁ c₂‖ = 1 := by
  rw [relativeTransferFactor_def, norm_mul, norm_inv, norm_endoscopicKappa, norm_endoscopicKappa,
    inv_one, mul_one]

/-- For trivial endoscopy $s = 1$, `relativeTransferFactor` is identically $1$. -/
theorem relativeTransferFactor_eq_one_of_s_eq_one (hs : D.s = 1)
    (c₁ c₂ : StableConjClassQuot F G γ) :
    relativeTransferFactor F D hD γ hcent c₁ c₂ = 1 := by
  rw [relativeTransferFactor_def, endoscopicKappa_eq_one_of_s_eq_one F D hD γ hcent hs c₁,
    endoscopicKappa_eq_one_of_s_eq_one F D hD γ hcent hs c₂, inv_one, mul_one]

/-- **Weyl-scaled unramified transfer factor**
$\Delta(\gamma_c, \gamma_H) = \Delta_{\mathrm{base}} \cdot
\frac{|D_G(\gamma)|_F^{1/2}}{|D_H(\gamma_H)|_F^{1/2}} \cdot \kappa_s(c)$ across the stable
conjugacy class of $\gamma$. -/
@[expose] noncomputable def unramifiedTransferFactor (γH : LocalPoints F H) (Δ_base : ℂ)
    (c : StableConjClassQuot F G γ) : ℂ :=
  Δ_base * ((weylDiscriminantFactor F G γ / weylDiscriminantFactor F H γH : ℝ) : ℂ) *
    endoscopicKappa F D hD γ hcent c

/-- Exact Weyl-discriminant quotient norm law for `unramifiedTransferFactor`. -/
theorem norm_unramifiedTransferFactor (γH : LocalPoints F H) (Δ_base : ℂ)
    (c : StableConjClassQuot F G γ) :
    ‖unramifiedTransferFactor F D hD γ hcent γH Δ_base c‖ =
      ‖Δ_base‖ * (weylDiscriminantFactor F G γ / weylDiscriminantFactor F H γH) := by
  have hnn : 0 ≤ weylDiscriminantFactor F G γ / weylDiscriminantFactor F H γH :=
    div_nonneg (weylDiscriminantFactor_nonneg F G γ) (weylDiscriminantFactor_nonneg F H γH)
  rw [unramifiedTransferFactor, norm_mul, norm_mul, norm_endoscopicKappa, mul_one,
    Complex.norm_of_nonneg hnn]

/-- Relative covariance of `unramifiedTransferFactor` across stable conjugacy classes:
$\Delta(\gamma_{c_1}, \gamma_H) = \Delta_{\mathrm{rel}}(c_1, c_2) \cdot
\Delta(\gamma_{c_2}, \gamma_H)$. -/
theorem unramifiedTransferFactor_rel (γH : LocalPoints F H) (Δ_base : ℂ)
    (c₁ c₂ : StableConjClassQuot F G γ) :
    unramifiedTransferFactor F D hD γ hcent γH Δ_base c₁ =
      relativeTransferFactor F D hD γ hcent c₁ c₂ *
        unramifiedTransferFactor F D hD γ hcent γH Δ_base c₂ := by
  have hne : endoscopicKappa F D hD γ hcent c₂ ≠ 0 := by
    intro h0
    have hn := norm_endoscopicKappa F D hD γ hcent c₂
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  dsimp [unramifiedTransferFactor, relativeTransferFactor]
  calc
    Δ_base * ↑(weylDiscriminantFactor F G γ / weylDiscriminantFactor F H γH) *
        endoscopicKappa F D hD γ hcent c₁ =
      (endoscopicKappa F D hD γ hcent c₁ *
          (endoscopicKappa F D hD γ hcent c₂)⁻¹ * endoscopicKappa F D hD γ hcent c₂) *
        (Δ_base * ↑(weylDiscriminantFactor F G γ / weylDiscriminantFactor F H γH)) := by
      rw [mul_assoc (endoscopicKappa F D hD γ hcent c₁), inv_mul_cancel₀ hne, mul_one, mul_comm]
    _ = _ := by ring

/-- **Non-degenerate elliptic $\mathrm{SL}_2(\mathbb{Q}_3)$ orbital witness**: the elliptic elements
`sl2EllipticGamma` and `sl2EllipticGammaPrime` in $\mathrm{SL}_2(\mathbb{Q}_3)$ are stably conjugate
but not rationally conjugate, and for normalized hyperspecial orbit measures the spherical unit
element $\mathbf{1}_{\mathrm{SL}_2(\mathbb{Z}_3)}$ has orbital integral $1$ on `sl2EllipticGamma`
and $0$ on `sl2EllipticGammaPrime`. -/
theorem sl2Elliptic_kappa_ne_stable_witness
    (μ : OrbitMeasure ℚ_[3] sl2Scheme3 sl2EllipticGamma)
    (μ' : OrbitMeasure ℚ_[3] sl2Scheme3 sl2EllipticGammaPrime)
    (hμ : μ (Quotient.mk (QuotientGroup.rightRel (centralizerSubgroup ℚ_[3] sl2Scheme3
      sl2EllipticGamma)) '' (hyperspecialSubgroup ℚ_[3] sl2Scheme3 : Set _)) = 1) :
    IsStablyConjugate ℚ_[3] sl2Scheme3 sl2EllipticGamma sl2EllipticGammaPrime ∧
      ¬ IsRationallyConjugate ℚ_[3] sl2Scheme3 sl2EllipticGamma sl2EllipticGammaPrime ∧
      orbitalIntegral ℚ_[3] sl2Scheme3 sl2EllipticGamma
        (sphericalHeckeUnit ℚ_[3] sl2Scheme3) μ = 1 ∧
      orbitalIntegral ℚ_[3] sl2Scheme3 sl2EllipticGammaPrime
        (sphericalHeckeUnit ℚ_[3] sl2Scheme3) μ' = 0 :=
  ⟨isStablyConjugate_sl2Elliptic, not_isRationallyConjugate_sl2Elliptic,
    orbitalIntegral_sl2EllipticGamma_eq_one μ hμ,
    orbitalIntegral_sl2EllipticGammaPrime_eq_zero μ'⟩

end LanglandsShelstadTransferFactors

end AutomorphicForm

/-! ### 3. Schneider–Teitelbaum Locally `ℚ_p`-Analytic Distribution Algebras `D(ℤ_p, K)` -/

namespace PowerSeries

/-- The $R$-subalgebra of formal power series converging on the open disc of radius $R_0$. -/
@[expose] noncomputable def OnOpenDisc.subalgebra (R : Type*) [NormedCommRing R] (R₀ : ℝ) :
    Subalgebra R (PowerSeries R) :=
  { PowerSeries.OnOpenDisc.subring R R₀ with
    algebraMap_mem' := fun a ↦
      PowerSeries.OnOpenDisc.mem_subring.mpr (PowerSeries.onOpenDisc_C a) }

@[simp]
theorem OnOpenDisc.mem_subalgebra {R : Type*} [NormedCommRing R] {R₀ : ℝ} {f : PowerSeries R} :
    f ∈ PowerSeries.OnOpenDisc.subalgebra R R₀ ↔ f.OnOpenDisc R₀ :=
  PowerSeries.OnOpenDisc.mem_subring

end PowerSeries

namespace Representation

section DistributionAlgebra

variable (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

/-- **Schneider–Teitelbaum locally $\mathbb{Q}_p$-analytic distribution algebra**
$D(\mathbb{Z}_p, K)$, wrapping `TauCeti.LocallyAnalyticDistribution p K` with its convolution ring
and $K$-algebra structure induced by Mahler/Amice moments. -/
structure PadicDistributionAlgebra where
  /-- Underlying locally analytic distribution in `TauCeti.LocallyAnalyticDistribution p K`. -/
  toDist : TauCeti.LocallyAnalyticDistribution p K

namespace PadicDistributionAlgebra

variable {p K}

@[ext]
theorem ext {μ ν : PadicDistributionAlgebra p K} (h : μ.toDist = ν.toDist) : μ = ν := by
  cases μ; cases ν; congr

noncomputable instance instZero : Zero (PadicDistributionAlgebra p K) where
  zero := ⟨0⟩

noncomputable instance instAdd : Add (PadicDistributionAlgebra p K) where
  add μ ν := ⟨μ.toDist + ν.toDist⟩

noncomputable instance instNeg : Neg (PadicDistributionAlgebra p K) where
  neg μ := ⟨-μ.toDist⟩

noncomputable instance instSub : Sub (PadicDistributionAlgebra p K) where
  sub μ ν := ⟨μ.toDist - ν.toDist⟩

noncomputable instance instNSMul : SMul ℕ (PadicDistributionAlgebra p K) where
  smul n μ := ⟨n • μ.toDist⟩

noncomputable instance instZSMul : SMul ℤ (PadicDistributionAlgebra p K) where
  smul z μ := ⟨z • μ.toDist⟩

noncomputable instance instSMul : SMul K (PadicDistributionAlgebra p K) where
  smul c μ := ⟨c • μ.toDist⟩

@[simp]
theorem toDist_zero : (0 : PadicDistributionAlgebra p K).toDist = 0 := rfl

@[simp]
theorem toDist_add (μ ν : PadicDistributionAlgebra p K) :
    (μ + ν).toDist = μ.toDist + ν.toDist := rfl

@[simp]
theorem toDist_neg (μ : PadicDistributionAlgebra p K) : (-μ).toDist = -μ.toDist := rfl

@[simp]
theorem toDist_sub (μ ν : PadicDistributionAlgebra p K) :
    (μ - ν).toDist = μ.toDist - ν.toDist := rfl

@[simp]
theorem toDist_smul (c : K) (μ : PadicDistributionAlgebra p K) :
    (c • μ).toDist = c • μ.toDist := rfl

section NormedAlgebra

variable [NormedAlgebra ℚ_[p] K]

/-- Underlying bijection onto `PowerSeries.OnOpenDisc.subalgebra K 1` via the Amice transform. -/
@[expose] noncomputable def toOpenDiscEquiv :
    PadicDistributionAlgebra p K ≃ PowerSeries.OnOpenDisc.subalgebra K 1 where
  toFun μ := ⟨TauCeti.LocallyAnalyticDistribution.amiceTransform μ.toDist,
    PowerSeries.OnOpenDisc.mem_subalgebra.mpr
      (TauCeti.LocallyAnalyticDistribution.onOpenDisc_amiceTransform μ.toDist)⟩
  invFun F := ⟨TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc p
    (PowerSeries.OnOpenDisc.mem_subalgebra.mp F.2)⟩
  left_inv μ := ext (TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc_amiceTransform μ.toDist)
  right_inv F := Subtype.ext (TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc p
    (PowerSeries.OnOpenDisc.mem_subalgebra.mp F.2))

@[simp]
theorem coe_toOpenDiscEquiv (μ : PadicDistributionAlgebra p K) :
    (toOpenDiscEquiv μ : PowerSeries K) =
      TauCeti.LocallyAnalyticDistribution.amiceTransform μ.toDist := rfl

noncomputable instance instOne : One (PadicDistributionAlgebra p K) where
  one := toOpenDiscEquiv.symm 1

noncomputable instance instMul : Mul (PadicDistributionAlgebra p K) where
  mul μ ν := toOpenDiscEquiv.symm (toOpenDiscEquiv μ * toOpenDiscEquiv ν)

noncomputable instance instPow : Pow (PadicDistributionAlgebra p K) ℕ where
  pow μ n := toOpenDiscEquiv.symm (toOpenDiscEquiv μ ^ n)

noncomputable instance instNatCast : NatCast (PadicDistributionAlgebra p K) where
  natCast n := toOpenDiscEquiv.symm n

noncomputable instance instIntCast : IntCast (PadicDistributionAlgebra p K) where
  intCast z := toOpenDiscEquiv.symm z

noncomputable instance instCommRing : CommRing (PadicDistributionAlgebra p K) :=
  toOpenDiscEquiv.injective.commRing toOpenDiscEquiv
    (Subtype.ext (map_zero TauCeti.LocallyAnalyticDistribution.amiceTransform))
    (toOpenDiscEquiv.apply_symm_apply 1)
    (fun μ ν ↦ Subtype.ext
      (map_add TauCeti.LocallyAnalyticDistribution.amiceTransform μ.toDist ν.toDist))
    (fun _ _ ↦ toOpenDiscEquiv.apply_symm_apply _)
    (fun μ ↦ Subtype.ext (map_neg TauCeti.LocallyAnalyticDistribution.amiceTransform μ.toDist))
    (fun μ ν ↦ Subtype.ext
      (map_sub TauCeti.LocallyAnalyticDistribution.amiceTransform μ.toDist ν.toDist))
    (fun n μ ↦ Subtype.ext
      (map_nsmul TauCeti.LocallyAnalyticDistribution.amiceTransform n μ.toDist))
    (fun z μ ↦ Subtype.ext
      (map_zsmul TauCeti.LocallyAnalyticDistribution.amiceTransform z μ.toDist))
    (fun _ _ ↦ toOpenDiscEquiv.apply_symm_apply _)
    (fun n ↦ toOpenDiscEquiv.apply_symm_apply (n : PowerSeries.OnOpenDisc.subalgebra K 1))
    (fun z ↦ toOpenDiscEquiv.apply_symm_apply (z : PowerSeries.OnOpenDisc.subalgebra K 1))

/-- **Amice ring isomorphism** identifying `PadicDistributionAlgebra p K` with the subring
`PowerSeries.OnOpenDisc.subalgebra K 1` of open-unit-disc power series over `K`. -/
@[expose] noncomputable def amiceRingEquiv :
    PadicDistributionAlgebra p K ≃+* PowerSeries.OnOpenDisc.subalgebra K 1 :=
  { toOpenDiscEquiv with
    map_mul' := fun _ _ ↦ toOpenDiscEquiv.apply_symm_apply _
    map_add' := fun μ ν ↦ Subtype.ext
      (map_add TauCeti.LocallyAnalyticDistribution.amiceTransform μ.toDist ν.toDist) }

noncomputable instance instIsDomain : IsDomain (PadicDistributionAlgebra p K) :=
  Function.Injective.isDomain amiceRingEquiv amiceRingEquiv.injective

noncomputable instance instModule : Module K (PadicDistributionAlgebra p K) :=
  Function.Injective.module K
    { toFun := toOpenDiscEquiv
      map_zero' := Subtype.ext (map_zero TauCeti.LocallyAnalyticDistribution.amiceTransform)
      map_add' := fun μ ν ↦ Subtype.ext
        (map_add TauCeti.LocallyAnalyticDistribution.amiceTransform μ.toDist ν.toDist) }
    toOpenDiscEquiv.injective
    (fun c μ ↦ Subtype.ext
      (map_smul TauCeti.LocallyAnalyticDistribution.amiceTransform c μ.toDist))

noncomputable instance instAlgebra : Algebra K (PadicDistributionAlgebra p K) :=
  let hsmul : ∀ (c : K) (ξ : PadicDistributionAlgebra p K),
      amiceRingEquiv (c • ξ) = c • amiceRingEquiv ξ := fun c ξ ↦
    Subtype.ext (map_smul TauCeti.LocallyAnalyticDistribution.amiceTransform c ξ.toDist)
  Algebra.ofModule
    (fun c μ ν ↦ amiceRingEquiv.injective <| by
      rw [map_mul, hsmul, hsmul, map_mul, smul_mul_assoc])
    (fun c μ ν ↦ amiceRingEquiv.injective <| by
      rw [map_mul, hsmul, hsmul, map_mul, mul_smul_comm])

/-- **Schneider–Teitelbaum Amice $K$-algebra isomorphism**:
$D(\mathbb{Z}_p, K) \simeq_{\mathrm{Alg}_K} \mathcal{O}(B_1(0)_K)$. -/
@[expose] noncomputable def amiceAlgEquiv :
    PadicDistributionAlgebra p K ≃ₐ[K] PowerSeries.OnOpenDisc.subalgebra K 1 :=
  { amiceRingEquiv with
    commutes' := fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        ← map_one (amiceRingEquiv (p := p) (K := K))]
      exact Subtype.ext (map_smul TauCeti.LocallyAnalyticDistribution.amiceTransform c
        (1 : PadicDistributionAlgebra p K).toDist) }

@[simp]
theorem coe_amiceAlgEquiv (μ : PadicDistributionAlgebra p K) :
    (amiceAlgEquiv μ : PowerSeries K) =
      TauCeti.LocallyAnalyticDistribution.amiceTransform μ.toDist := rfl

/-- Fréchet stage seminorm $q_h(\mu) = \|\mu|_{\mathrm{LA}_h(K)}\|$ on $D(\mathbb{Z}_p, K)$. -/
@[expose] noncomputable def stageSeminorm (h : ℕ) : Seminorm K (PadicDistributionAlgebra p K) :=
  (TauCeti.LocallyAnalyticDistribution.stageSeminorm h).comp
    ({ toFun := toDist
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      PadicDistributionAlgebra p K →ₗ[K] TauCeti.LocallyAnalyticDistribution p K)

@[simp]
theorem stageSeminorm_apply (h : ℕ) (μ : PadicDistributionAlgebra p K) :
    stageSeminorm h μ = TauCeti.LocallyAnalyticDistribution.stageSeminorm h μ.toDist := rfl

/-- The Fréchet stage seminorms increase monotonically with the analytic level $h$. -/
theorem stageSeminorm_mono (μ : PadicDistributionAlgebra p K) :
    Monotone fun h ↦ stageSeminorm h μ :=
  TauCeti.LocallyAnalyticDistribution.stageSeminorm_mono μ.toDist

/-- The Fréchet stage seminorms separate points of `PadicDistributionAlgebra p K`. -/
theorem eq_zero_of_forall_stageSeminorm_eq_zero {μ : PadicDistributionAlgebra p K}
    (hμ : ∀ h : ℕ, stageSeminorm h μ = 0) : μ = 0 :=
  ext (TauCeti.LocallyAnalyticDistribution.eq_zero_of_forall_stageSeminorm_eq_zero hμ)

/-- **Exact Fréchet submultiplicativity** $q_h(\mu * \nu) \le q_h(\mu) \, q_h(\nu)$ of every
analytic stage seminorm on `PadicDistributionAlgebra p K`, without loss of analytic level. -/
theorem stageSeminorm_mul_le (h : ℕ) (μ ν : PadicDistributionAlgebra p K) :
    stageSeminorm h (μ * ν) ≤ stageSeminorm h μ * stageSeminorm h ν := by
  have hcoe : TauCeti.LocallyAnalyticDistribution.amiceTransform (μ * ν).toDist =
      TauCeti.LocallyAnalyticDistribution.amiceTransform μ.toDist *
        TauCeti.LocallyAnalyticDistribution.amiceTransform ν.toDist :=
    congrArg Subtype.val
      (toOpenDiscEquiv.apply_symm_apply (toOpenDiscEquiv μ * toOpenDiscEquiv ν))
  rw [stageSeminorm_apply, stageSeminorm_apply, stageSeminorm_apply,
    TauCeti.LocallyAnalyticDistribution.stageSeminorm_eq_amiceDualNorm,
    TauCeti.LocallyAnalyticDistribution.stageSeminorm_eq_amiceDualNorm,
    TauCeti.LocallyAnalyticDistribution.stageSeminorm_eq_amiceDualNorm, hcoe]
  refine TauCeti.amiceDualNorm_mul_le ?_ ?_
  · simpa only [TauCeti.norm_natCast_eq_norm_padic (p := p)] using
      TauCeti.LocallyAnalyticDistribution.bddAbove_norm_coeff_amiceTransform_mul_norm_factorial
        μ.toDist h
  · simpa only [TauCeti.norm_natCast_eq_norm_padic (p := p)] using
      TauCeti.LocallyAnalyticDistribution.bddAbove_norm_coeff_amiceTransform_mul_norm_factorial
        ν.toDist h

/-- Canonical $K$-linear embedding of bounded measures $D_{\mathrm{meas}}(\mathbb{Z}_p, K)$ into the
locally analytic distribution algebra `PadicDistributionAlgebra p K`. -/
@[expose] noncomputable def ofMeasure :
    AbstractMeasure ℤ_[p] K K →ₗ[K] PadicDistributionAlgebra p K where
  toFun μ := ⟨TauCeti.LocallyAnalyticDistribution.ofMeasure μ⟩
  map_add' μ ν := ext (map_add _ μ ν)
  map_smul' c μ := ext (map_smul _ c μ)

/-- Density of locally analytic functions implies injectivity of `ofMeasure`. -/
theorem ofMeasure_injective : Function.Injective (ofMeasure (p := p) (K := K)) :=
  fun _ _ h ↦ TauCeti.LocallyAnalyticDistribution.ofMeasure_injective (congrArg toDist h)

/-- **Dirac distribution** $\delta_x \in D(\mathbb{Z}_p, K)$ at $x \in \mathbb{Z}_p$. -/
@[expose] noncomputable def dirac (x : ℤ_[p]) : PadicDistributionAlgebra p K :=
  ofMeasure (AbstractMeasure.dirac K x)

/-- At $0 \in \mathbb{Z}_p$, the Dirac distribution $\delta_0$ is the convolution identity $1$. -/
@[simp]
theorem dirac_zero : dirac (p := p) (K := K) 0 = 1 := by
  apply amiceRingEquiv.injective
  rw [map_one]
  apply Subtype.ext
  simp [amiceRingEquiv, dirac, ofMeasure, AbstractMeasure.amiceTransform_dirac,
    PowerSeries.binomialSeries_zero]

/-- Convolution law $\delta_{x + y} = \delta_x * \delta_y$ for Dirac distributions on
$\mathbb{Z}_p$. -/
theorem dirac_add (x y : ℤ_[p]) :
    dirac (p := p) (K := K) (x + y) = dirac x * dirac y := by
  apply amiceRingEquiv.injective
  rw [map_mul]
  apply Subtype.ext
  simp [amiceRingEquiv, dirac, ofMeasure, AbstractMeasure.amiceTransform_dirac,
    PowerSeries.binomialSeries_add]

end NormedAlgebra

end PadicDistributionAlgebra

end DistributionAlgebra

namespace PadicDistributionAlgebra

/-- **Infinitesimal Lie generator** $\log(1 + T) \in D(\mathbb{Z}_p, \mathbb{Q}_p)$, whose Amice
transform is the open-unit-disc logarithm series `PowerSeries.log`. -/
noncomputable def infinitesimalLog (p : ℕ) [Fact p.Prime] :
    PadicDistributionAlgebra p ℚ_[p] :=
  ⟨TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc p (PowerSeries.onOpenDisc_log (K := ℚ_[p]))⟩

/-- **Strict containment of measures in locally analytic distributions**: `infinitesimalLog p` lies
in $D(\mathbb{Z}_p, \mathbb{Q}_p)$ but not in the image of bounded measures `ofMeasure`. -/
theorem infinitesimalLog_notMem_range_ofMeasure (p : ℕ) [Fact p.Prime] :
    infinitesimalLog p ∉ LinearMap.range (ofMeasure (p := p) (K := ℚ_[p])) := by
  rintro ⟨μ, hμ⟩
  exact TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc_log_notMem_range_ofMeasure (p := p)
    ⟨μ, by simpa [ofMeasure, infinitesimalLog] using congrArg toDist hμ⟩

/-- **Schneider–Teitelbaum module-to-representation functor**: any module $V$ over
$D(\mathbb{Z}_p, \mathbb{Q}_p)$ (compatible with $\mathbb{Q}_p$) inherits a locally analytic
representation structure of $(\mathrm{Multiplicative}\,\mathbb{Z}_p,
\mathfrak{gl}_1(\mathbb{Q}_p))$ with group action via `dirac` and Lie action via
`infinitesimalLog`. -/
noncomputable def toPartiallyAnalytic (p : ℕ) [Fact p.Prime] (V : Type*)
    [AddCommGroup V] [Module ℚ_[p] V] [Module (PadicDistributionAlgebra p ℚ_[p]) V]
    [IsScalarTower ℚ_[p] (PadicDistributionAlgebra p ℚ_[p]) V] :
    Representation.PartiallyAnalytic ℚ_[p] (Multiplicative ℤ_[p])
      (Matrix (Fin 1) (Fin 1) ℚ_[p]) Unit V :=
  Representation.PartiallyAnalytic.ofSupported
    { toFun := fun g ↦
        (LinearMap.lsmul (PadicDistributionAlgebra p ℚ_[p]) V
          (dirac (Multiplicative.toAdd g))).restrictScalars ℚ_[p]
      map_one' := LinearMap.ext fun v ↦ by
        change dirac (p := p) (K := ℚ_[p]) 0 • v = v
        rw [dirac_zero, one_smul]
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun v ↦ by
        change dirac (p := p) (K := ℚ_[p]) (Multiplicative.toAdd (g₁ * g₂)) • v =
          dirac (p := p) (K := ℚ_[p]) (Multiplicative.toAdd g₁) •
            (dirac (p := p) (K := ℚ_[p]) (Multiplicative.toAdd g₂) • v)
        rw [toAdd_mul, dirac_add, mul_smul] }
    (fun _ ↦
      { toFun := fun M ↦
          (LinearMap.lsmul (PadicDistributionAlgebra p ℚ_[p]) V
            (M 0 0 • infinitesimalLog p)).restrictScalars ℚ_[p]
        map_add' := fun M₁ M₂ ↦ LinearMap.ext fun v ↦ by
          simp [add_smul]
        map_smul' := fun c M ↦ LinearMap.ext fun v ↦ by
          simp [mul_smul]
        map_lie' := fun {M₁ M₂} ↦ LinearMap.ext fun v ↦ by
          let m₁ : ℚ_[p] := M₁ 0 0
          let m₂ : ℚ_[p] := M₂ 0 0
          have hM : ⁅M₁, M₂⁆ 0 0 = 0 := by
            simp only [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply,
              Fin.sum_univ_one]
            exact sub_eq_zero.mpr (mul_comm _ _)
          have hlhs : (⁅M₁, M₂⁆ 0 0 • infinitesimalLog p) • v = 0 := by
            rw [hM, zero_smul, zero_smul]
          have hrhs : (m₁ • infinitesimalLog p) • ((m₂ • infinitesimalLog p) • v) -
              (m₂ • infinitesimalLog p) • ((m₁ • infinitesimalLog p) • v) = 0 := by
            rw [← mul_smul, ← mul_smul, mul_comm (m₁ • infinitesimalLog p), sub_self]
          exact hlhs.trans hrhs.symm })
    Set.univ
    (fun {σ τ} hne ↦ absurd (Subsingleton.elim σ τ) hne)
    (fun {_} hnot ↦ absurd (Set.mem_univ _) hnot)

/-- Every $D(\mathbb{Z}_p, \mathbb{Q}_p)$-module equipped with `toPartiallyAnalytic` is locally
analytic at `Set.univ`. -/
theorem isLocallyAnalyticAt_toPartiallyAnalytic (p : ℕ) [Fact p.Prime] (V : Type*)
    [AddCommGroup V] [Module ℚ_[p] V] [Module (PadicDistributionAlgebra p ℚ_[p]) V]
    [IsScalarTower ℚ_[p] (PadicDistributionAlgebra p ℚ_[p]) V] :
    (toPartiallyAnalytic p V).IsLocallyAnalyticAt Set.univ := by
  rw [toPartiallyAnalytic]
  exact PartiallyAnalytic.isLocallyAnalyticAt_ofSupported _ _ _
    (fun {σ τ} hne ↦ absurd (Subsingleton.elim σ τ) hne)
    (fun {_} hnot ↦ absurd (Set.mem_univ _) hnot)

end PadicDistributionAlgebra

end Representation
