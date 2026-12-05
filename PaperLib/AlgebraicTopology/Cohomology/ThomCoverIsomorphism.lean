module
public import PaperLib.AlgebraicTopology.Duality.ThomIsomorphism
public import TauCeti.Topology.VectorBundle.Thom.Class
import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Cup
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Pair
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.Homotopy.PuncturedStarConvex
import TauCeti.Topology.VectorBundle.MayerVietoris.Basic
/-!
# Thom Isomorphism over Finite Trivializing Covers and Compact Bases
This module proves the graded derivation law for pair connecting morphisms and establishes the
Thom isomorphism for finite-rank real vector bundles over trivial bundles, globally trivializable
bundles, finite trivializing open covers, and compact base spaces.

## Main declarations
- `TopPair.singularCohomologyδ_singularCup_left`: graded derivation law for pair connecting maps.
- `AlgebraicTopology.isThomIsoClass_trivial`: Thom isomorphism for trivial product bundles.
- `AlgebraicTopology.isThomIsoClass_of_baseSet_eq_univ`: Thom isomorphism for globally
  trivializable bundles.
- `AlgebraicTopology.isThomIsoClass_of_finite_trivializing_cover`: Thom isomorphism over finite
  trivializing open covers via relative Mayer--Vietoris gluing.
- `AlgebraicTopology.isThomIsoClass_of_compactSpace`: Thom isomorphism over compact bases.
-/
public section
noncomputable section
open Bundle CategoryTheory Limits MonoidalCategory HomologicalComplex Module Set TauCeti
open scoped DirectSum Simplicial Topology.Homotopy
universe w v u
local notation "tcMap" => TopCat.singularCohomologyMap
local notation "tpMap" => TopPair.singularCohomologyMap
local notation "tcCMap" => TopCat.singularCochainComplexMap
local notation "tOf" => TopCat.of
local notation "tHom" => TopCat.ofHom
local notation "mOf" => ModuleCat.of
local notation "cHom" => ConcreteCategory.congr_hom
local notation "Bij" => Function.Bijective
local notation "cComp" => ConcreteCategory.comp_apply
local notation "cId" => ConcreteCategory.id_apply
local notation "cIsoBij" => ConcreteCategory.isIso_iff_bijective
local notation "pFst" => TopPair.Hom.fst
local notation "toSS" => TopCat.toSSet.obj
local notation "cVal" => cochainValuesEquiv
local notation "cInc" => ContinuousMap.inclusion
local notation "cSub" => ContinuousMap.subtypeVal
local notation "contSub" => continuous_subtype_val
local notation "mvTo" => TopCat.singularCohomologyMayerVietorisToBiprod
local notation "mvFrom" => TopCat.singularCohomologyMayerVietorisFromBiprod
local notation "subZero" => ModuleCat.subsingleton_of_isZero
local notation "tcId" => TopCat.singularCohomologyMap_id
local notation "mcBip" => ModuleCat.biprodIsoProd
local notation "tOver" => thomPairOver
local notation "tOverM" => thomPairOverMap
local notation "cAssoc" => Category.assoc
local notation "tpInc" => TopPair.ofInclusion
local notation "bTriv" => Bundle.Trivial
local notation "tcMapComp" => TopCat.singularCohomologyMap_comp
local notation "mvToFst" => TopCat.singularCohomologyMayerVietorisToBiprod_fst
local notation "mvToSnd" => TopCat.singularCohomologyMayerVietorisToBiprod_snd
local notation "mvInlFrom" => TopCat.inl_singularCohomologyMayerVietorisFromBiprod
local notation "mvInrFrom" => TopCat.inr_singularCohomologyMayerVietorisFromBiprod
local notation "mvpFrom" => TopCat.singularCohomologyPairMayerVietorisFromBiprod
local notation "mvpTo" => TopCat.singularCohomologyPairMayerVietorisToBiprod
local notation "cupCochain" => TauCeti.ChainComplex.cupCochain
local notation "cupCycles" => TauCeti.ChainComplex.cupCycles
local notation "iCycCup" => TauCeti.ChainComplex.iCycles_cupCycles
local notation "leSymmApp" => LinearEquiv.apply_symm_apply
local notation "mcHomExt" => ModuleCat.hom_ext
local notation "lmExt" => LinearMap.ext
local notation "mcMono" => ModuleCat.mono_iff_injective
local notation "mcBipA" => ModuleCat.biprodIsoProd_hom_apply
local notation "tcCupNat" => TopCat.singularCup_naturality
local notation "tpCupNat" => TopPair.singularCup_naturality
local notation "mcComp" => ModuleCat.comp_apply
local notation "tpId" => TopPair.singularCohomologyMap_id
private abbrev mU (k : Type w) [CommRing k] : ModuleCat.{w} k := 𝟙_ (ModuleCat k)

private abbrev cH (x : TopCat.{w}) (k : Type w) [CommRing k] (m : ModuleCat.{w} k) (n : ℕ) :=
  TopCat.singularCohomology (R := 𝟙_ (ModuleCat k)) (k := k) (M := m) x n

private abbrev pH (p : TopPair.{w}) (k : Type w) [CommRing k] (m : ModuleCat.{w} k) (n : ℕ) :=
  TopPair.singularCohomology (R := 𝟙_ (ModuleCat k)) (k := k) (M := m) p n

private abbrev tcM (k : Type w) [CommRing k] (m : ModuleCat.{w} k) {X Y : TopCat.{w}} :=
  TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := m) (X := X) (Y := Y)

private abbrev tpM (k : Type w) [CommRing k] (m : ModuleCat.{w} k) {P Q : TopPair.{w}} :=
  TopPair.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k) (M := m) (P := P) (P' := Q)

private abbrev sCup (x : TopCat.{w}) (k : Type w) [CommRing k] (m : ModuleCat.{w} k)
    (p q n : ℕ) (h : p + q = n) :=
  TopCat.singularCup (k := k) (u := (λ_ (𝟙_ (ModuleCat k))).inv) (μ := (ρ_ m).hom) x p q n h

private abbrev pCup (P : TopPair.{w}) (k : Type w) [CommRing k] (m : ModuleCat.{w} k)
    (p q n : ℕ) (h : p + q = n) :=
  TopPair.singularCup (k := k) (u := (λ_ (𝟙_ (ModuleCat k))).inv) (μ := (ρ_ m).hom) P p q n h
namespace TopPair
section ConnectingCup
local instance instFinCoprodPSR0 {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] :
    HasFiniteCoproducts C := hasFiniteCoproducts_of_hasCoproducts C

local instance instFinBiprodPSR0 {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] :
    HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteCoproducts

/-- Graded derivation `δ((j^* a) ⌣ b) = (-1)^p • (a ⌣ δ b)` for pair connecting morphisms. -/
theorem singularCohomologyδ_singularCup_left {C : Type u} [Category.{v} C] [Abelian C]
    [HasCoproducts.{w} C] [MonoidalCategory C] [MonoidalPreadditive C] {R S T M N L : C}
    (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C] (P : TopPair.{w})
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {p q n q' m : ℕ}
    (hpq : p + q = n) (hq : q + 1 = q') (hn : n + 1 = m) (hpq' : p + q' = m)
    (a : P.fst.singularCohomology R k M p) (b : P.snd.singularCohomology S k N q) :
    P.singularCohomologyδ T k L n m hn
        (P.snd.singularCup k u μ p q n hpq (TopCat.singularCohomologyMap P.map p a) b) =
      ((-1 : ℤ) ^ p) • P.singularCup k u μ p q' m hpq' a
        (P.singularCohomologyδ S k N q q' hq b) := by
  subst hq hn hpq; obtain ⟨α, rfl⟩ := moduleCat_homologyπ_surjective _ p a; obtain ⟨ζ, hζ⟩ :=
    moduleCat_homologyπ_surjective _ (q + 1) (P.singularCohomologyδ S k N q (q + 1) rfl b); obtain
    ⟨y₂, β, hdy₂, hgy₂, rfl⟩ := (P.shortExact_singularCochainComplexShortComplex S k
    N).moduleCat_exists_d_eq_of_δ_eq q (q + 1) rfl b ζ hζ.symm
  have hdα : ((toSS P.fst).chainComplex R).d (p + 1) p ≫ (P.fst.singularCochainComplex R k
    M).iCycles p α = 0 := by
    rw [← TauCeti.ChainComplex.linearYonedaObj_d_apply]; exact (P.fst.singularCochainComplex R k
      M).moduleCat_d_iCycles_apply p (p + 1) α
  let α' : ((toSS P.fst).chainComplex R).X p ⟶ M := (P.fst.singularCochainComplex R k M).iCycles p
    α; let ζ' : (P.singularChainComplex S).X (q + 1) ⟶ N := (P.singularCochainComplex S k N).iCycles
    (q + 1) ζ; let y₂' : ((toSS P.fst).chainComplex S).X q ⟶ N := y₂; let x₂ :
    (P.fst.singularCochainComplex T k L).X (p + q) := cupCochain k (P.fst.alexanderWhitneyDiagonal
    u) μ p q (p + q) rfl α' y₂'; let z₃ := cupCycles k (P.snd.alexanderWhitneyDiagonal u) μ p q (p +
    q) rfl (cyclesMap (tcCMap P.map) p α) β; let z₁ := ((-1 : ℤ) ^ p) • cupCycles k
    (P.rightAlexanderWhitneyDiagonal u) μ p (q + 1) (p + q + 1) hpq' α ζ;
    rw [moduleCat_homologyMap_homologyπ (tcCMap P.map) p α, TopCat.singularCup_homologyπ, ← hζ,
    TopPair.singularCup_homologyπ, ← map_zsmul (((P.singularCochainComplex T k L).homologyπ (p + q +
    1)).hom)]; refine (P.shortExact_singularCochainComplexShortComplex T k L).moduleCat_δ_homologyπ
    (p + q) (p + q + 1) rfl z₃ x₂ ?_ z₁ ?_; {
    rw [singularCochainComplexShortComplex_g_eq, TopCat.singularCochainComplexMap_f_apply]; have
      hnat := (TauCeti.ChainComplex.cupCochain_naturality (k := k) (P.fst.alexanderWhitneyDiagonal
      u) μ (P.snd.alexanderWhitneyDiagonal u) (SSet.chainComplexMap (TopCat.toSSet.map P.map) T)
      (SSet.chainComplexMap (TopCat.toSSet.map P.map) R) (SSet.chainComplexMap (TopCat.toSSet.map
      P.map) S) (TopCat.alexanderWhitneyDiagonal_naturality P.map u) p q (p + q) rfl α' y₂').symm
    have hg' : (SSet.chainComplexMap (TopCat.toSSet.map P.map) S).f q ≫ y₂' =
      (P.snd.singularCochainComplex S k N).iCycles q β := (by
      rw [← TopCat.singularCochainComplexMap_f_apply, ← singularCochainComplexShortComplex_g_eq];
        exact hgy₂); have hαm : (SSet.chainComplexMap (TopCat.toSSet.map P.map) R).f p ≫ α' =
      (P.snd.singularCochainComplex R k M).iCycles p (cyclesMap (tcCMap P.map) p α) :=
      (by rw [moduleCat_iCycles_cyclesMap_apply, TopCat.singularCochainComplexMap_f_apply]);
      rw [hnat, hg', hαm, iCycCup] }; {
    have hdy₂' : ((toSS P.fst).chainComplex S).d (q + 1) q ≫ y₂' = (P.singularChainComplexπ S).f (q
      + 1) ≫ ζ' := (by rw [← TauCeti.ChainComplex.linearYonedaObj_d_apply, hdy₂]; rfl); change
      (P.singularChainComplexπ T).f (p + q + 1) ≫ (P.singularCochainComplex T k L).iCycles (p + q +
      1) z₁ = ((P.fst.singularCochainComplex T k L).d (p + q) (p + q + 1)) x₂; have hsmul :
      (P.singularChainComplexπ T).f (p + q + 1) ≫ (((-1 : ℤ) ^ p) • cupCochain k
      (P.rightAlexanderWhitneyDiagonal u) μ p (q + 1) (p + q + 1) hpq' α' ζ') = ((-1 : ℤ) ^ p) •
      ((P.singularChainComplexπ T).f (p + q + 1) ≫ cupCochain k (P.rightAlexanderWhitneyDiagonal u)
      μ p (q + 1) (p + q + 1) hpq' α' ζ') := Preadditive.comp_zsmul _ _ _; have hi :
      (P.singularCochainComplex T k L).iCycles (p + q + 1) z₁ = ((-1 : ℤ) ^ p) • cupCochain k
      (P.rightAlexanderWhitneyDiagonal u) μ p (q + 1) (p + q + 1) hpq' α' ζ' :=
      (by dsimp only [z₁]; rw [map_zsmul, iCycCup]; rfl); rw [hi, hsmul,
      P.singularChainComplexπ_f_cupCochain_rightAlexanderWhitneyDiagonal u μ p (q + 1) (p + q + 1)
      hpq' α' ζ']
    have hRHS : ((P.fst.singularCochainComplex T k L).d (p + q) (p + q + 1)) x₂ = ((-1 : ℤ) ^ p) •
      cupCochain k (P.fst.alexanderWhitneyDiagonal u) μ p (q + 1) (p + q + 1) hpq' α'
      ((P.singularChainComplexπ S).f (q + 1) ≫ ζ') := by
      change ((toSS P.fst).chainComplex T).d (p + q + 1) (p + q) ≫ x₂ = _;
        rw [TauCeti.ChainComplex.d_comp_cupCochain, hdα, map_zero, LinearMap.zero_apply, zero_add];
        exact congrArg (fun φ : ((toSS P.fst).chainComplex S).X (q + 1) ⟶ N ↦ ((-1 : ℤ) ^ p) •
        cupCochain k (P.fst.alexanderWhitneyDiagonal u) μ p (q + 1) (p + q + 1) hpq' α' φ) hdy₂'
    exact hRHS.symm }
end ConnectingCup
end TopPair
namespace AlgebraicTopology
section ProductThomIsomorphism
private lemma tcCompA {X Y Z : TopCat.{w}} {K : Type w} [CommRing K] {R M : ModuleCat.{w} K} (f : X
    ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (a : Z.singularCohomology R K M n) : tcMap f n (tcMap g n a) = tcMap (f
    ≫ g) n a := by rw [tcMapComp, cComp]

private lemma tpCompA {P Q S : TopPair.{w}} {K : Type w} [CommRing K] {R M : ModuleCat.{w} K} (f : P
    ⟶ Q) (g : Q ⟶ S) (n : ℕ) (a : S.singularCohomology R K M n) : tpMap f n (tpMap g n a) = tpMap (f
    ≫ g) n a := by rw [TopPair.singularCohomologyMap_comp, cComp]

private lemma bijComp2 {α β γ : Type*} {f : α → γ} {g₁ : α → β} {g₂ : β → γ} (h₁ : Bij g₁) (h₂ : Bij
    g₂) (hf : ∀ a, f a = g₂ (g₁ a)) : Bij f := (funext hf : f = g₂ ∘ g₁) ▸ h₂.comp h₁

private lemma bijComp3 {α β γ δ : Type*} {f : α → δ} {g₁ : α → β} {g₂ : β → γ} {g₃ : γ → δ} (h₁ :
    Bij g₁) (h₂ : Bij g₂) (h₃ : Bij g₃) (hf : ∀ a, f a = g₃ (g₂ (g₁ a))) : Bij f := (funext hf : f =
    g₃ ∘ g₂ ∘ g₁) ▸ h₃.comp (h₂.comp h₁)

private lemma bijTcHomEq {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] {K : Type w}
    [CommRing K] (M : ModuleCat.{w} K) (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) : Bij ((tcM K
      M)
    (tHom e.toFun) n) := by
  obtain ⟨H₁⟩ := e.left_inv; obtain ⟨H₂⟩ := e.right_inv
  have hL : (tcM K M) (tHom e.toFun) n ≫ tcMap (tHom e.invFun) n = 𝟙 _ := by
    rw [← tcMapComp, TopCat.Homotopy.congr_singularCohomologyMap (f := tHom e.invFun ≫ tHom e.toFun)
      (g := 𝟙 (tOf Y)) H₂, tcId]
  have hR : (tcM K M) (tHom e.invFun) n ≫ tcMap (tHom e.toFun) n = 𝟙 _ := (by
    rw [← tcMapComp, TopCat.Homotopy.congr_singularCohomologyMap (f := tHom e.toFun ≫ tHom e.invFun)
      (g := 𝟙 (tOf X)) H₁, tcId]); have : IsIso ((tcM K M) (tHom e.toFun) n) := ⟨tcMap (tHom
    e.invFun) n, hL, hR⟩; exact (cIsoBij _).1 this

private lemma bijTcIso {X Y : TopCat.{w}} {K : Type w} [CommRing K] (M : ModuleCat.{w} K) (e : X ≅
    Y) (n : ℕ) : Bij ((tcM K M) e.hom n) :=
  (cIsoBij _).1 ((TauCeti.singularCohomologyFunctor (mU K) K M n).map_isIso e.hom.op)

private lemma bijTpIso {P Q : TopPair.{w}} {K : Type w} [CommRing K] (M : ModuleCat.{w} K) (e : P ≅
    Q) (n : ℕ) : Bij ((tpM K M) e.hom n) :=
  (cIsoBij _).1 ((TopPair.singularCohomologyFunctor (mU K) K M n).map_isIso e.hom.op)

private lemma sCupUnitR {X : TopCat.{w}} {K : Type w} [CommRing K] (M : ModuleCat.{w} K) (p : ℕ) (a
    : (cH X K M p)) : (sCup X K M p 0 p (Nat.add_zero p)) a (X.singularCohomologyOne K) = a := by
  rw [TopCat.singularCohomologyOne_def]; exact X.singularCup_constSingularCocycle_right K (u := (λ_
    _).inv) (μ := (ρ_ M).hom) (η := 𝟙 (mU K))
    (by rw [whiskerLeft_id, Category.comp_id, Category.comp_id, unitors_inv_equal])
    (by rw [whiskerLeft_id, Category.id_comp]) (Nat.add_zero p) a

private def sph0Bool : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ≃ₜ ULift.{w} Bool :=
  have hval (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : x.1 0 = 1 ∨ x.1 0 = -1 := by
    have h1 := mem_sphere_zero_iff_norm.1 x.2; rw [EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] at h1; exact (abs_eq (zero_le_one' ℝ)).1 h1
  { toFun := fun x ↦ ULift.up (decide (0 < x.1 0))
    invFun := fun b ↦ if b.down then ⟨EuclideanSpace.single 0 1, by simp⟩
      else ⟨-EuclideanSpace.single 0 1, by simp⟩
    left_inv := fun x ↦ by
      rcases hval x with h1 | hm1; {
        simp only [h1, zero_lt_one, decide_true, ↓reduceIte]; ext i; fin_cases i; simp [h1] }; {
        simp only [hm1, show ¬ (0 < (-1 : ℝ)) by norm_num, decide_false, Bool.false_eq_true,
          ↓reduceIte]; ext i; fin_cases i; simp [hm1] }
    right_inv := fun b ↦ by rcases b with ⟨_ | _⟩ <;> simp
    continuous_toFun := continuous_def.2 fun s _ ↦ by
      have hf0 : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ x.1 0 :=
        (EuclideanSpace.proj 0).continuous.comp contSub; have hp := isOpen_lt (f := fun _ ↦ (0 : ℝ))
        continuous_const hf0; have hn := isOpen_lt (g := fun _ ↦ (0 : ℝ)) hf0 continuous_const;
        by_cases ht : ULift.up true ∈ s <;> by_cases hf : ULift.up false ∈ s
      · convert isOpen_univ
        exact eq_univ_of_forall fun x ↦ by by_cases h : 0 < x.1 0 <;> simp [h, ht, hf]
      · convert hp using 1; ext x; by_cases h : 0 < x.1 0 <;> simp [h, ht, hf]
      · convert hn using 1; ext x; rcases hval x with hx | hx <;>
          simp [hx, show ¬ (0 < (-1 : ℝ)) by norm_num, ht, hf]
      · convert isOpen_empty
        exact eq_empty_of_forall_notMem fun x ↦ by by_cases h : 0 < x.1 0 <;> simp [h, ht, hf]
    continuous_invFun := continuous_of_discreteTopology }

private lemma bijProdBool {K : Type w} [CommRing K]
    (B : Type w) [TopologicalSpace B] (M : ModuleCat.{w} K) (p : ℕ) :
    let X := tOf (B × ULift.{w} Bool)
    let iT : tOf B ⟶ X :=
      tHom ⟨fun b ↦ (b, ULift.up true), continuous_id.prodMk continuous_const⟩
    let iF : tOf B ⟶ X := tHom ⟨fun b ↦ (b, ULift.up false), continuous_id.prodMk continuous_const⟩
    Bij (fun z : (cH X K M p) ↦ (tcMap iT p z, tcMap iF p z)) := by
  intro X iT iF; let U : Set X := Prod.snd ⁻¹' {ULift.up true}; let V : Set X := Prod.snd ⁻¹'
    {ULift.up false}; have hU : IsOpen U := (isOpen_discrete _).preimage continuous_snd; have hV :
    IsOpen V := (isOpen_discrete _).preimage continuous_snd; have hUV : U ∪ V = Set.univ :=
    (by ext ⟨_, ⟨b⟩⟩; cases b <;> simp [U, V]); have : IsEmpty ↥(U ∩ V) := ⟨fun ⟨_, h⟩ ↦
    Bool.noConfusion (congrArg ULift.down (h.1.symm.trans h.2))⟩; have hzInter (n : ℕ) : IsZero
    ((tOf ↥(U ∩ V)).singularCohomology (mU K) K M n) := TauCeti.isZero_singularCohomology_of_isEmpty
    (mU K) K M _ n
  have hmono : Mono (mvTo (mU K) K M U V p) := by
    cases p with
    | zero => exact TopCat.mono_singularCohomologyMayerVietorisToBiprod_zero _ K M hU hV hUV
    | succ q =>
      exact (TopCat.singularCohomologyMayerVietoris_exact₁ _ K M hU hV hUV q (q + 1) rfl).mono_g
        ((hzInter q).eq_of_src _ _)
  have hepi : Epi (mvTo (mU K) K M U V p) := (TopCat.singularCohomologyMayerVietoris_exact₂ _ K M hU
    hV hUV p).epi_f ((hzInter p).eq_of_tgt _ _); have : IsIso (mvTo (mU K) K M U V p) :=
    isIso_of_mono_of_epi _; let sliceIso (b₀ : Bool) : tOf B ≅ tOf ↥(Prod.snd ⁻¹' {ULift.up b₀} :
    Set (B × ULift.{w} Bool)) := TopCat.isoOfHomeo
      { toFun := fun b ↦ ⟨(b, ULift.up b₀), rfl⟩, invFun := fun q ↦ q.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨_, ⟨_⟩⟩, ht⟩ ↦ by cases congrArg ULift.down ht; rfl
        continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
        continuous_invFun := continuous_fst.comp contSub }
  refine bijComp2 ((cIsoBij (mvTo (mU K) K M U V p ≫ (mcBip _ _).hom)).1 inferInstance) ((bijTcIso M
    (sliceIso true) p).prodMap (bijTcIso M (sliceIso false) p)) fun z ↦ ?_
  rw [cComp, mcBipA]; refine Prod.ext ?_ ?_; {
    have h1 := cHom (mvToFst (mU K) K M U V p) z; rw [cComp] at h1; dsimp [Prod.map_apply]; rw [h1,
      tcCompA]; rfl }; {
    have h2 := cHom (mvToSnd (mU K) K M U V p) z; rw [cComp] at h2; dsimp [Prod.map_apply]; rw [h2,
      tcCompA]; rfl }

private lemma exSplitBool (K : Type w) [CommRing K] :
    ∃ θ : (tOf (ULift.{w} Bool)).singularCohomology (mU K) K
        (mU K) 0,
      ∀ (B : Type w) [TopologicalSpace B] (M : ModuleCat.{w} K) (p : ℕ),
        let X := tOf (B × ULift.{w} Bool)
        let pr₁ : X ⟶ tOf B := tHom ⟨Prod.fst, continuous_fst⟩
        let pr₂ : X ⟶ tOf (ULift.{w} Bool) := tHom ⟨Prod.snd, continuous_snd⟩
        Bij (fun ba :
            (cH (tOf B) K M p) ×
              (cH (tOf B) K M p) ↦
          tcMap pr₁ p ba.1 +
            (sCup X K M p 0 p (Nat.add_zero p))
              (tcMap pr₁ p ba.2)
              (tcMap pr₂ 0 θ)) := by
  let P0 := PUnit.{w + 1}; let eP0 : tOf (P0 × ULift.{w} Bool) ≅ tOf (ULift.{w} Bool) :=
    TopCat.isoOfHomeo (Homeomorph.punitProd (ULift.{w} Bool)); obtain ⟨θ₀, hθ₀⟩ := (bijProdBool (K
    := K) P0 (mU K) 0).2 ((tOf P0).singularCohomologyOne K, 0); refine ⟨tcMap eP0.inv 0 θ₀, fun B _
      M
    p ↦ ?_⟩
  intro X pr₁ pr₂; let iB (b₀ : Bool) : tOf B ⟶ X := tHom ⟨fun b ↦ (b, ULift.up b₀),
    continuous_id.prodMk continuous_const⟩; let cB : tOf B ⟶ tOf P0 := tHom (ContinuousMap.const B
    PUnit.unit); let pP (b₀ : Bool) : tOf P0 ⟶ tOf (P0 × ULift.{w} Bool) := tHom ⟨fun u ↦ (u,
    ULift.up b₀), continuous_id.prodMk continuous_const⟩
  have hθPull (b₀ : Bool) : tcMap (iB b₀) 0 (tcMap pr₂ 0 (tcMap eP0.inv 0 θ₀)) = tcMap cB 0 (tcMap
    (pP b₀) 0 θ₀) := by
    have hcomp : (iB b₀ ≫ pr₂) ≫ eP0.inv = cB ≫ pP b₀ := rfl; rw [tcCompA, tcCompA, hcomp, ←
      tcCompA]
  have hθ0T : tcMap (pP true) 0 θ₀ = (tOf P0).singularCohomologyOne K := (Prod.ext_iff.1 hθ₀).1;
    have hθ0F : tcMap (pP false) 0 θ₀ = 0 := (Prod.ext_iff.1 hθ₀).2; have hθT : tcMap (iB true) 0
    (tcMap pr₂ 0 (tcMap eP0.inv 0 θ₀)) = (tOf B).singularCohomologyOne K :=
    (by rw [hθPull true, hθ0T, TopCat.singularCohomologyMap_singularCohomologyOne]); have hθF :
    tcMap (iB false) 0 (tcMap pr₂ 0 (tcMap eP0.inv 0 θ₀)) = 0 :=
    (by rw [hθPull false, hθ0F, map_zero]); refine (Function.Bijective.of_comp_iff' (bijProdBool (K
         := K) B M p) _).1 ?_
  have hEq : ((fun z ↦ (tcMap (iB true) p z, tcMap (iB false) p z)) ∘ (fun ba : (cH (tOf B) K M p) ×
    (cH (tOf B) K M p) ↦ tcMap pr₁ p ba.1 + (sCup X K M p 0 p (Nat.add_zero p)) (tcMap pr₁ p ba.2)
    (tcMap pr₂ 0 (tcMap eP0.inv 0 θ₀)))) = fun ba ↦ (ba.1 + ba.2, ba.1) := by
    funext ⟨b, a⟩; have hi1 (b₀ : Bool) (y : (cH (tOf B) K M p)) : tcMap (iB b₀) p (tcMap pr₁ p y) =
      y := (by have hid : iB b₀ ≫ pr₁ = 𝟙 (tOf B) := rfl; rw [tcCompA, hid, tcId, cId]); refine
      Prod.ext ?_ ?_; {
      change tcMap (iB true) p (tcMap pr₁ p b + _) = _; rw [map_add, ← tcCupNat, hi1 true b, hi1
        true a, hθT, sCupUnitR] }; {
      change tcMap (iB false) p (tcMap pr₁ p b + _) = _; rw [map_add, ← tcCupNat, hi1 false b, hi1
        false a, hθF, map_zero, add_zero] }
  rw [hEq]
  exact ⟨fun ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ h ↦ by
      cases (Prod.ext_iff.1 h).2; exact Prod.ext rfl (add_left_cancel (Prod.ext_iff.1 h).1),
    fun ⟨x, y⟩ ↦ ⟨(y, x - y), by simp⟩⟩

private lemma exSplitFiber (F : Type w) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (K : Type w) [CommRing K]
    (d : ℕ) (hr : finrank ℝ F = d + 1) :
    ∃ θ : (tOf ↥({0}ᶜ : Set F)).singularCohomology (mU K) K
        (mU K) d,
      ∀ (B : Type w) [TopologicalSpace B] (M : ModuleCat.{w} K) (p : ℕ),
        let X := tOf (B × ↥({0}ᶜ : Set F))
        let pr₁ : X ⟶ tOf B := tHom ⟨Prod.fst, continuous_fst⟩
        let pr₂ : X ⟶ tOf ↥({0}ᶜ : Set F) := tHom ⟨Prod.snd, continuous_snd⟩
        Bij (fun ba :
            (cH (tOf B) K M (p + d)) ×
              (cH (tOf B) K M p) ↦
          tcMap pr₁ (p + d) ba.1 +
            (sCup X K M p d (p + d) rfl)
              (tcMap pr₁ p ba.2)
              (tcMap pr₂ d θ)) := by
  cases d with
  | zero =>
    obtain ⟨θB, hθB⟩ := exSplitBool K; let hSph : ContinuousMap.HomotopyEquiv ↥({0}ᶜ : Set F)
      (ULift.{w} Bool) := (complSingletonHomotopyEquivSphere (0 : F)).trans
      ((sphereHomeomorphOfFinrankEq (hr.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n :=
      1)).symm)).trans sph0Bool).toHomotopyEquiv; refine ⟨tcMap (tHom hSph.toFun) 0 θB, fun B _ M p
      ↦ ?_⟩
    intro X pr₁ pr₂; let hProd := (ContinuousMap.HomotopyEquiv.refl B).prodCongr hSph; refine
      bijComp2 (hθB B M p) (bijTcHomEq M hProd p) fun ⟨b, a⟩ ↦ ?_
    change _ = tcMap (tHom hProd.toFun) p _; rw [map_add, ← tcCupNat, tcCompA, tcCompA, tcCompA,
      tcCompA]; rfl
  | succ k =>
    let S := TopCat.sphere.{w} (k + 1); let θS := singularCohomologyTopCatSphereGenerator K k; let
      hSph : ContinuousMap.HomotopyEquiv ↥({0}ᶜ : Set F) S := (complSingletonHomotopyEquivSphere (0
      : F)).trans ((sphereHomeomorphOfFinrankEq (hr.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n :=
      k + 2)).symm)).trans Homeomorph.ulift.symm).toHomotopyEquiv; refine ⟨tcMap (tHom hSph.toFun)
      (k + 1) θS, fun B _ M p ↦ ?_⟩
    intro X pr₁ pr₂; let YB := tOf B; let x₀ : S := ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩;
      let eSlant := (TopCat.singularCohomologySphereProdSlantEquiv (k := K) M YB x₀ p).symm; let toT
      : X ⟶ S ⊗ YB := CartesianMonoidalCategory.lift (pr₂ ≫ tHom hSph.toFun) pr₁; let qFst : tOf (↥S
      × B) ⟶ S := tHom ⟨Prod.fst, continuous_fst⟩; let qSnd : tOf (↥S × B) ⟶ YB := tHom ⟨Prod.snd,
      continuous_snd⟩; let pIso : S ⊗ YB ≅ tOf (↥S × B) :=
      { hom := tHom ⟨fun q ↦ (CartesianMonoidalCategory.fst S YB q,
            CartesianMonoidalCategory.snd S YB q),
          (CartesianMonoidalCategory.fst S YB).hom.continuous.prodMk (CartesianMonoidalCategory.snd
            S YB).hom.continuous⟩
        inv := CartesianMonoidalCategory.lift qFst qSnd
        hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ (by simp; rfl) (by simp; rfl)
        inv_hom_id := TopCat.ext fun q ↦ Prod.ext
          (cHom (CartesianMonoidalCategory.lift_fst qFst qSnd) q)
          (cHom (CartesianMonoidalCategory.lift_snd qFst qSnd) q) }
    let hSwap : ContinuousMap.HomotopyEquiv ↥X (↥S × B) := (Homeomorph.prodComm B ↥({0}ᶜ : Set
      F)).toHomotopyEquiv.trans (hSph.prodCongr (ContinuousMap.HomotopyEquiv.refl B)); have hToFac :
      toT = tHom hSwap.toFun ≫ pIso.inv := CartesianMonoidalCategory.hom_ext _ _
      (by simp [toT, pIso, hSwap]; rfl) (by simp [toT, pIso, hSwap]; rfl)
    have hIsoMap : Bij ((tcM K M) toT (p + (k + 1))) := by
      rw [hToFac]; dsimp only [tcM]
      rw [tcMapComp]; exact (bijTcHomEq M hSwap (p + (k + 1))).comp (bijTcIso M pIso.symm (p
        + (k + 1)))
    let sFlip : (YB.singularCohomology (mU K) K M (p + (k + 1)) × (cH YB K M p)) ≃ _ :=
      { toFun := fun ba ↦ (ba.1, ((-1 : ℤ) ^ ((k + 1) * p)) • ba.2)
        invFun := fun ba ↦ (ba.1, ((-1 : ℤ) ^ ((k + 1) * p)) • ba.2)
        left_inv := fun ⟨_, _⟩ ↦ by simp [smul_smul, ← mul_pow]
        right_inv := fun ⟨_, _⟩ ↦ by simp [smul_smul, ← mul_pow] }
    refine bijComp3 sFlip.bijective eSlant.bijective hIsoMap fun ⟨b, a⟩ ↦ ?_
    have hθEq : tcMap pr₂ (k + 1) (tcMap (tHom hSph.toFun) (k + 1) θS) = tcMap (pr₂ ≫ tHom
      hSph.toFun) (k + 1) θS := tcCompA pr₂ (tHom hSph.toFun) (k + 1) θS
    have hRHS : (tcM K M) toT (p + (k + 1)) (eSlant (b, ((-1 : ℤ) ^ ((k + 1) * p)) • a)) = tcMap pr₁
      (p + (k + 1)) b + ((-1 : ℤ) ^ ((k + 1) * p)) • X.singularCup K (λ_ (mU K)).inv (λ_ M).hom (k +
      1) p (p + (k + 1)) (add_comm (k + 1) p) (tcMap (pr₂ ≫ tHom hSph.toFun) (k + 1) θS) (tcMap pr₁
      p a) := by
      dsimp only [eSlant]; rw [TopCat.singularCohomologySphereProdSlantEquiv_symm_apply, map_add, ←
        tcCupNat, tcCompA, tcCompA, tcCompA, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_fst]; congr 1; change (X.singularCup K (λ_ (mU K)).inv (λ_
        M).hom (k + 1) p (p + (k + 1)) (add_comm (k + 1) p) (tcMap (pr₂ ≫ tHom hSph.toFun) (k + 1)
        θS)) (tcMap pr₁ p (((-1 : ℤ) ^ ((k + 1) * p)) • a)) = _; rw [map_zsmul, map_zsmul]
    have hcomm := X.singularCup_gradedComm K (u := (λ_ _).inv) (u' := (λ_ _).inv)
      (by rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal]) (μ := (λ_ M).hom)
      (μ' := (ρ_ M).hom)
      (by rw [braiding_tensorUnit_left, cAssoc, Iso.inv_hom_id, Category.comp_id]) (h := add_comm (k
           + 1) p) (tcMap (pr₂ ≫ tHom hSph.toFun) (k + 1) θS) (tcMap pr₁ p a); dsimp only [sFlip,
      Equiv.coe_fn_mk]; rw [hθEq, hRHS, ← hcomm]

private lemma exBijThomTriv (B : Type w) [TopologicalSpace B] (F : Type w) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (K : Type w) [CommRing K] (r : ℕ) (hr : finrank ℝ F =
    r) : ∃ u₀ : (pH (thomPair F (bTriv B F)) K ((mU K)) r), ∀ (M : ModuleCat.{w} K) (p m : ℕ) (h : p
      + r
    = m), Bij (thomMap F (bTriv B F) M r p m h u₀) := by
  cases r with
  | zero =>
    have : Subsingleton F := finrank_zero_iff.1 hr; let P := thomPair F (bTriv B F); have : IsEmpty
      P.snd := ⟨fun v ↦ (mem_zeroSectionCompl.1 v.2) (Subsingleton.elim v.1.2 0)⟩; let u₀ :
      (pH P K ((mU K)) 0) :=
      inv (P.singularCohomologyπ (mU K) K (mU K) 0)
        ((tOf (TotalSpace F (bTriv B F))).singularCohomologyOne K)
    refine ⟨u₀, fun M p m h ↦ ?_⟩
    have hm : p = m := (Nat.add_zero p).symm.trans h; subst hm; refine
      (Function.Bijective.of_comp_iff' ((cIsoBij (P.singularCohomologyπ _ K M p)).1 inferInstance)
      _).1 ?_
    have hEq : (P.singularCohomologyπ (mU K) K M p ∘ thomMap F (bTriv B F) M 0 p p (Nat.add_zero p)
      u₀) = tcMap (thomPairProj F (bTriv B F)) p := (by
      funext a; rw [Function.comp_apply, thomMap_apply, TopPair.singularCohomologyπ_singularCup,
        show P.singularCohomologyπ _ K _ 0 u₀ = _ from IsIso.inv_hom_id_apply _ _]; exact sCupUnitR
        M p _); exact hEq.symm ▸ (thomPairProjCohomologyEquiv F (bTriv B F) _ K M p).bijective
  | succ d =>
    obtain ⟨θ, hθ⟩ := exSplitFiber F K d hr; let P := prodThomPair B F; let sndDel : P.snd ⟶ tOf
      ↥({0}ᶜ : Set F) := TopPair.Hom.snd (prodThomPairSnd B F); let w₀ := P.singularCohomologyδ
      (mU K) K (mU K) d (d + 1) rfl (tcMap sndDel d θ); refine ⟨tpMap (trivialThomPairIso B F).hom
        (d
      + 1) w₀, fun M p m h ↦ ?_⟩
    subst h; let prB : P.fst ⟶ tOf B := tHom ⟨Prod.fst, continuous_fst⟩
    suffices hProdBij : Bij (fun a : (cH (tOf B) K M p) ↦ P.singularCup K (λ_ (mU K)).inv (ρ_ M).hom
      p
      (d + 1) (p + (d + 1)) rfl (tcMap prB p a) w₀) by
      refine bijComp2 hProdBij (bijTpIso M (trivialThomPairIso B F) (p + (d + 1))) fun a ↦ ?_
      change thomMap F (bTriv B F) M (d + 1) p (p + (d + 1)) rfl _ a = tpMap (trivialThomPairIso B
        F).hom (p + (d + 1)) _; have hfac : pFst (trivialThomPairIso B F).hom ≫ prB = thomPairProj F
        (bTriv B F) := TopCat.ext fun v ↦ (congrArg Prod.fst (trivialThomPairIso_hom_fst_apply B F
        v)).trans (thomPairProj_apply F (bTriv B F) v).symm; rw [thomMap_apply, ← tpCupNat, tcCompA,
        hfac]
    have hprBBij (n : ℕ) : Bij ((tcM K M) prB n) := bijTcHomEq M
        { toFun := ⟨Prod.fst, continuous_fst⟩
          invFun := ⟨fun b ↦ (b, (0 : F)), continuous_id.prodMk continuous_const⟩
          left_inv := ⟨{ toFun := fun tq ↦ (tq.2.1, ((tq.1 : ℝ) • tq.2.2 : F))
                         continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
                           ((continuous_subtype_val.comp continuous_fst).smul (continuous_snd.comp
                             continuous_snd))
                         map_zero_left := fun _ ↦ by simp
                         map_one_left := fun _ ↦ by simp }⟩
          right_inv := ContinuousMap.Homotopic.refl _ } n
    have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (M := F) (by omega); obtain
      ⟨v₀, hv₀⟩ := exists_ne (0 : F); let sec : tOf B ⟶ P.snd := tHom ⟨fun b ↦ ⟨(b, v₀), hv₀⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
    have hmapInj (n : ℕ) : Function.Injective ((tcM K M) P.map n) := by
      intro x y hxy; obtain ⟨bx, rfl⟩ := (hprBBij n).2 x; obtain ⟨by_, rfl⟩ := (hprBBij n).2 y; have
        hsec : sec ≫ P.map ≫ prB = 𝟙 (tOf B) := rfl; have hx := congrArg (tcMap sec n) hxy;
        rw [tcCompA, tcCompA, tcCompA, tcCompA, cAssoc, hsec, tcId, cId, cId] at hx; rw [hx]
    let delIso : P.snd ≅ tOf (B × ↥({0}ᶜ : Set F)) := TopCat.isoOfHomeo
        { toFun := fun q ↦ (q.1.1, ⟨q.1.2, q.2⟩), invFun := fun q ↦ ⟨(q.1, q.2.1), q.2.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          continuous_toFun := (continuous_fst.comp contSub).prodMk
            ((continuous_snd.comp contSub).subtype_mk _)
          continuous_invFun := (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
    let sFn := fun ba : (cH (tOf B) K M (p + d)) × (cH (tOf B) K M p) ↦ tcMap (P.map ≫ prB) (p + d)
      ba.1 + (sCup P.snd K M p d (p + d) rfl) (tcMap (P.map ≫ prB) p ba.2) (tcMap sndDel d θ)
    have hsBij : Bij sFn := by
      refine bijComp2 (hθ B M p) (bijTcIso M delIso (p + d)) fun ⟨b, a⟩ ↦ ?_
      rw [map_add, ← tcCupNat, tcCompA, tcCompA, tcCompA, show delIso.hom ≫ tHom ⟨Prod.fst,
        continuous_fst⟩ = P.map ≫ prB from TopCat.ext fun _ ↦ rfl, show delIso.hom ≫ tHom ⟨Prod.snd,
        continuous_snd⟩ = sndDel from TopCat.ext fun q ↦ Subtype.ext (((TopPair.Hom.w_apply
        (prodThomPairSnd B F) q).trans (prodThomPairSnd_fst_apply (B := B) (F := F) q.1)).symm)]
    have hδSplit (b : (cH (tOf B) K M (p + d))) (a : (cH (tOf B) K M p)) : P.singularCohomologyδ (mU
      K)
      K M (p + d) (p + (d + 1)) (by omega) (sFn (b, a)) = ((-1 : ℤ) ^ p) • P.singularCup K (λ_
                                     (mU K)).inv (ρ_ M).hom p (d + 1) (p + (d + 1)) rfl (tcMap prB p
      a) w₀ := (by
      change P.singularCohomologyδ _ K M _ _ _ (_ + _) = _
      rw [map_add, ← tcCompA, ← tcCompA, show P.singularCohomologyδ _ K M (p + d) (p + (d + 1))
        (by omega) (tcMap P.map (p + d) (tcMap prB (p + d) b)) = 0 by
          simpa only [cComp, ModuleCat.hom_zero, LinearMap.zero_apply] using cHom
            (P.singularCohomologyMap_comp_singularCohomologyδ _ K M (p + d) (p + (d + 1))
            (by omega)) (tcMap prB (p + d) b),
        zero_add]
      exact P.singularCohomologyδ_singularCup_left K (λ_ _).inv (ρ_ M).hom rfl rfl (by omega) rfl
        (tcMap prB p a) (tcMap sndDel d θ)); let ψL : (cH (tOf B) K M p) →ₗ[K] P.singularCohomology
      (mU K) K M (p + (d + 1)) := (P.singularCup K (λ_ (mU K)).inv (ρ_ M).hom p (d + 1) (p + (d +
        1))
      rfl ∘ₗ (tcMap prB p).hom).flip w₀; change Bij ψL; refine ⟨?_, fun y ↦ ?_⟩; {
      rw [injective_iff_map_eq_zero]; intro a ha
      have hδ0 : P.singularCohomologyδ (mU K) K M (p + d) (p + (d + 1)) (by omega)
          (sFn (0, a)) = 0 := by rw [hδSplit 0 a]; change ((-1 : ℤ) ^ p) • ψL a = 0; simp [ha]
      obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 (P.singularCohomology_exact_subspace
        _ K M (p + d) (p + (d + 1)) (by omega)) _ hδ0; obtain ⟨b', rfl⟩ := (hprBBij (p + d)).2 x
      have hEqSplit : sFn (0, a) = sFn (b', 0) := (by
        rw [← hx, tcCompA]; change _ = tcMap (P.map ≫ prB) (p + d) b' + _; rw [map_zero, map_zero,
          LinearMap.zero_apply, add_zero]); exact (Prod.ext_iff.1 (hsBij.1 hEqSplit)).2 }; {
      have hπy : P.singularCohomologyπ (mU K) K M (p + (d + 1)) y = 0 := hmapInj (p + (d + 1)) <| by
          simpa only [cComp, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] using cHom
            (P.singularCohomologyπ_comp_singularCohomologyMap _ K M (p + (d + 1))) y
      obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 (P.singularCohomology_exact_relative
        _ K M (p + d) (p + (d + 1)) (by omega)) (((-1 : ℤ) ^ p) • y)
        (by rw [map_zsmul, hπy, smul_zero]); obtain ⟨⟨b, a⟩, hba⟩ := hsBij.2 z; refine ⟨a, ?_⟩
      have key : ((-1 : ℤ) ^ p) • ψL a = ((-1 : ℤ) ^ p) • y := (hδSplit b a).symm.trans
        (by rw [hba]; exact hz); have key' := congrArg (((-1 : ℤ) ^ p) • ·) key; rwa [smul_smul, ←
        mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, smul_smul, ← mul_pow, neg_mul_neg,
        one_mul, one_pow, one_smul] at key' }

private lemma exInv0Thom {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type w} [CommRing K] (u₀ u :
    (pH (thomPair F (bTriv B F)) K ((mU K)) (finrank ℝ F))) (c : (cH (tOf B) K ((mU K)) 0)) (hc :
      thomMap F
    (bTriv B F) (mU K) (finrank ℝ F) 0 (finrank ℝ F) (Nat.zero_add _) u₀ c = u) (hu : IsThomClass F
    (bTriv B F) u) : ∃ c' : (cH (tOf B) K ((mU K)) 0), (tOf B).singularCup K (λ_ (mU K)).inv (λ_
      (mOf K
    K)).hom 0 0 0 rfl c c' = (tOf B).singularCohomologyOne K ∧ (tOf B).singularCup K (λ_ (mU K)).inv
    (λ_ (mOf K K)).hom 0 0 0 rfl c' c = (tOf B).singularCohomologyOne K := by
  let XB := tOf B; let SX0 := toSS XB; let CB := XB.singularCochainComplex (mU K) K (mU K); let vK
    :=
    cVal K (mU K) SX0; obtain ⟨γ, rfl⟩ := moduleCat_homologyπ_surjective CB 0 c; let v : SX0 _⦋0⦌ →
    (mU K) := vK 0 (CB.iCycles 0 γ)
  have hunit (s0 : SX0 _⦋0⦌) : IsUnit (v s0 : K) := by
    let b : B := TopCat.toSSetObj₀Equiv s0; let P0 := tOf PUnit.{w + 1}; let ptB : P0 ⟶ XB := tHom
      (ContinuousMap.const PUnit.{w + 1} b); let sP0 : (toSS P0) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm
      PUnit.unit
    have hsEq : (TopCat.toSSet.map ptB).app (Opposite.op ⦋0⦌) sP0 = s0 :=
      TopCat.toSSetObj₀Equiv.injective <| by
        change ptB (TopCat.toSSetObj₀Equiv sP0) = b; rw [Equiv.apply_symm_apply]; rfl
    let r_b : K := TopCat.singularCohomologyPointEval K P0 0 (tcMap ptB 0 (CB.homologyπ 0 γ)); have
      hptEq : tcMap ptB 0 (CB.homologyπ 0 γ) = r_b • P0.singularCohomologyOne K :=
      TopCat.singularCohomologyPointEval_zero_eq_smul K P0 _
    have hv_eq_rb : (v s0 : K) = r_b := by
      have hval := cochainValuesEquiv_chainComplexMap K (mU K) (toSS P0) (TopCat.toSSet.map ptB) 0
        (CB.iCycles 0 γ) sP0; rw [hsEq] at hval; let CP0 := P0.singularCochainComplex (mU K) K (mU
          K)
      have hcyc : cyclesMap (tcCMap ptB) 0 γ = r_b • P0.constSingularCocycle K (𝟙 (mU K)) :=
        sub_eq_zero.1 (CP0.moduleCat_eq_zero_of_homologyπ_eq_zero (by simp) _ <| by
          rw [map_sub, ← moduleCat_homologyMap_homologyπ, map_smul, ←
            TopCat.singularCohomologyOne_def, hptEq, sub_self])
      have hiCyc := congrArg (CP0.iCycles 0) hcyc; rw [moduleCat_iCycles_cyclesMap_apply,
        TopCat.singularCochainComplexMap_f_apply, map_smul, TopCat.iCycles_constSingularCocycle]
        at hiCyc; have hiCyc' : ((SSet.chainComplexMap (TopCat.toSSet.map ptB) (mU K)).f 0 ≫
        (CB.iCycles 0 γ : (SX0.chainComplex (mU K)).X 0 ⟶ (mU K))) = r_b • (toSS P0).constCochain (𝟙
        (mU K)) := hiCyc; have hconst := congrFun (congrArg (cVal K (mU K) (toSS P0) 0) hiCyc') sP0;
        refine hval.symm.trans (hconst.trans ?_)
      rw [← coe_cochainValuesLinearEquiv, map_smul, Pi.smul_apply, coe_cochainValuesLinearEquiv,
        cochainValuesEquiv_apply, ← cComp, SSet.ιChainComplex_constCochain]; change r_b • (1 : K) =
        r_b; rw [smul_eq_mul, mul_one]
    rw [hv_eq_rb]; have hfib := singularCohomologyMap_fiberThomPairMap_thomMap (M := (mU K)) F
      (bTriv
      B F) b (Nat.zero_add (finrank ℝ F)) u₀ (CB.homologyπ 0 γ); erw [hc] at hfib; let fibP :=
      TopPair.ofSubset (X := tOf (bTriv B F b)) ({0}ᶜ : Set (bTriv B F b))
    have hconstPull : TopCat.singularCohomologyMap (R := (mU K)) (k := K) (M := (mU K)) (tHom
      (ContinuousMap.const (bTriv B F b) b)) 0 (CB.homologyπ 0 γ) = r_b •
      fibP.fst.singularCohomologyOne K := by
      have hfac : tHom (ContinuousMap.const (bTriv B F b) b) = (tHom (ContinuousMap.const (bTriv B F
        b) PUnit.unit) : fibP.fst ⟶ P0) ≫ ptB := rfl; rw [hfac, ← tcCompA, hptEq, map_smul,
        TopCat.singularCohomologyMap_singularCohomologyOne]; rfl
    change tpMap (fiberThomPairMap F (bTriv B F) b) (finrank ℝ F) u =
      (pCup fibP K ((mU K)) 0 (finrank ℝ F) (finrank ℝ F) (Nat.zero_add _)) (tcMap (tHom
      (ContinuousMap.const (bTriv B F b) b)) 0 (CB.homologyπ 0 γ)) (tpMap (fiberThomPairMap F (bTriv
      B F) b) (finrank ℝ F) u₀) at hfib; rw [hconstPull, LinearMap.map_smul₂,
      TopCat.singularCohomologyOne_def] at hfib; erw [TopPair.singularCup_constSingularCocycle_left
      K fibP (u := (λ_ _).inv) (μ := (ρ_ (mU K)).hom) (η := 𝟙 (mU K))
      (by rw [id_whiskerRight, Category.comp_id])
      (by rw [id_whiskerRight, Category.id_comp, unitors_equal]) (Nat.zero_add (finrank ℝ F)) (tpMap
           (fiberThomPairMap F (bTriv B F) b) (finrank ℝ F) u₀)] at hfib; let eLoc :=
      singularCohomologyComplSingletonFinrankEquivSelf (k := K) (mOf K K)
      (OpenPartialHomeomorph.refl F) (Set.mem_univ (0 : F)); obtain ⟨s, hs⟩ :=
      Submodule.mem_span_singleton.1 (((isThomClass_iff.1 hu).2 b).symm ▸ Submodule.mem_top :
      eLoc.symm 1 ∈ _); rw [hfib, smul_smul] at hs; have hs1 := congrArg eLoc hs; rw [map_smul,
      leSymmApp, smul_eq_mul, mul_comm s r_b, mul_assoc] at hs1; exact isUnit_iff_exists_inv.2 ⟨_,
      hs1⟩
  let v' : SX0 _⦋0⦌ → (mU K) := fun s0 ↦ (((hunit s0).unit⁻¹ : Kˣ) : K); let φ' : CB.X 0 := (vK
    0).symm v'
  have hdφ' : CB.d 0 1 φ' = 0 := by
    apply (vK 1).injective
    erw [map_zero]; funext τ; erw [cochainValuesEquiv_linearYonedaObj_d K (mU K) SX0 0 φ' τ]; have
      hτ
      := congrFun (congrArg (vK 1) (CB.moduleCat_d_iCycles_apply 0 1 γ)) τ;
      erw [cochainValuesEquiv_linearYonedaObj_d K (mU K) SX0 0 (CB.iCycles 0 γ) τ, map_zero] at hτ;
      rw [Pi.zero_apply, Fin.sum_univ_two] at hτ; have hu01 : (hunit (SX0.δ 0 τ)).unit = (hunit
      (SX0.δ 1 τ)).unit := Units.ext (sub_eq_zero.1 (by simpa [v, sub_eq_add_neg] using hτ));
      rw [Fin.sum_univ_two]; simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
      neg_one_smul, Pi.zero_apply]; have hφ'e (s0 : _) : vK 0 φ' s0 = v' s0 := congrFun ((vK
      0).apply_symm_apply v') s0; rw [hφ'e, hφ'e]; change ((((hunit (SX0.δ 0 τ)).unit⁻¹ : Kˣ) : K) +
      -(((hunit (SX0.δ 1 τ)).unit⁻¹ : Kˣ) : K) : K) = 0; rw [hu01, add_neg_cancel]
  let γ' : CB.cycles 0 := CB.moduleCatCyclesMk φ' 1 (by simp) hdφ'
  have hcupEq (φ₁ φ₂ : CB.X 0) (hval : ∀ s0 : SX0 _⦋0⦌, (vK 0 φ₁ s0 : K) * (vK 0 φ₂ s0 : K) = 1) :
    cupCochain K (XB.alexanderWhitneyDiagonal (λ_ (mU K)).inv) (λ_ (mU K)).hom 0 0 0 rfl φ₁ φ₂ =
    SX0.constCochain (R := (mU K)) (𝟙 (mU K)) := by
    apply SSet.chainComplex_hom_ext; intro s0; apply mcHomExt; apply LinearMap.ext_ring
    have hcupσ := cHom (XB.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := K) (λ_ (mU
      K)).inv
      (λ_ (mU K)).hom 0 0 0 rfl φ₁ φ₂ s0) (1 : K); rw [show SimplexCategory.subinterval 0 0
      (by omega : 0 + 0 ≤ 0) = 𝟙 ⦋0⦌ from Subsingleton.elim _ _] at hcupσ; simp only [op_id,
      CategoryTheory.Functor.map_id_apply] at hcupσ; rw [hcupσ, SSet.ιChainComplex_constCochain,
      mcComp, mcComp, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      smul_eq_mul, ModuleCat.id_apply]; let φ₁' : (SX0.chainComplex (mU K)).X 0 ⟶ (mU K) := φ₁; let
      φ₂' : (SX0.chainComplex (mU K)).X 0 ⟶ (mU K) := φ₂; change (ConcreteCategory.hom
      (SX0.ιChainComplex s0 ≫ φ₁')) 1 * (ConcreteCategory.hom (SX0.ιChainComplex s0 ≫ φ₂')) 1 = 1;
      rw [cComp, cComp, ← cochainValuesEquiv_apply K (mU K) SX0 0 φ₁' s0, ← cochainValuesEquiv_apply
      K (mU K) SX0 0 φ₂' s0]; exact hval s0
  have hcup1 (z₁ z₂ : CB.cycles 0) (hz : ∀ s0 : SX0 _⦋0⦌, (vK 0 (CB.iCycles 0 z₁) s0 : K) * (vK 0
    (CB.iCycles 0 z₂) s0 : K) = 1) : XB.singularCup K (λ_ (mU K)).inv (λ_ (mOf K K)).hom 0 0 0 rfl
    (CB.homologyπ 0 z₁) (CB.homologyπ 0 z₂) = XB.singularCohomologyOne K := by
    change XB.singularCup K (λ_ _).inv (λ_ _).hom 0 0 0 rfl (CB.homologyπ 0 z₁) (CB.homologyπ 0 z₂)
      = _; rw [TopCat.singularCup_homologyπ, TopCat.singularCohomologyOne_def]; congr 1
    apply CB.moduleCat_iCycles_injective
    rw [iCycCup, TopCat.iCycles_constSingularCocycle]; exact hcupEq _ _ hz
  exact ⟨CB.homologyπ 0 γ', hcup1 γ γ' fun s0 ↦ by
      rw [iCycles_moduleCatCyclesMk, leSymmApp]; exact (hunit s0).mul_val_inv,
    hcup1 γ' γ fun s0 ↦ by
      rw [iCycles_moduleCatCyclesMk, leSymmApp]; exact (hunit s0).val_inv_mul⟩

/-- **Thom isomorphism for trivial real vector bundles**: `thomMap` is bijective in all degrees. -/
theorem isThomIsoClass_trivial {B : Type w} [TopologicalSpace B] (F : Type w)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Type w} [CommRing K] (M : ModuleCat.{w} K)
    {u : (thomPair F (Bundle.Trivial B F)).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F (Bundle.Trivial B F) u) :
    IsThomIsoClass F (Bundle.Trivial B F) M u := by
  intro p m h; rcases subsingleton_or_nontrivial K with _ | _; {
    have : Subsingleton ((tOf B).singularCohomology (mOf K K) K M p) := Module.subsingleton K _;
      have : Subsingleton ((thomPair F (bTriv B F)).singularCohomology (mOf K K) K M m) :=
      Module.subsingleton K _; exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0,
      Subsingleton.elim _ y⟩⟩ }; {
    obtain ⟨u₀, hu₀⟩ := exBijThomTriv B F K (finrank ℝ F) rfl; obtain ⟨c, hc⟩ := (hu₀ (mU K) 0
      (finrank ℝ F) (Nat.zero_add _)).2 u; obtain ⟨c', hcc', hc'c⟩ := exInv0Thom u₀ u c hc hu; let
      XB := tOf B; let mulR (x : (cH XB K ((mU K)) 0)) (a : (cH XB K M p)) :=
      (sCup XB K M p 0 p (Nat.add_zero p)) a x; have hmAsc (x y : (cH XB K ((mU K)) 0)) (a :
      (cH XB K M p)) : mulR y (mulR x a) = mulR (XB.singularCup K (λ_ (mU K)).inv (λ_ (mOf K K)).hom
        0
      0 0 rfl x y) a := TopCat.singularCup_assoc XB K (by monoidal) (by monoidal) (Nat.add_zero p)
      (Nat.add_zero p) rfl (Nat.add_zero p) a x y
    have hmulBij : Bij (mulR c) := ⟨fun a₁ a₂ ha ↦ by
          have h1 := congrArg (mulR c') ha; rw [hmAsc, hmAsc] at h1; have hmul1 (a : (cH XB K M p))
            :
            mulR (XB.singularCohomologyOne K) a = a := sCupUnitR M p a; change mulR (XB.singularCup
            K (λ_ _).inv (λ_ (mOf K K)).hom 0 0 0 rfl c c') a₁ = mulR (XB.singularCup K (λ_ _).inv
            (λ_ (mOf K K)).hom 0 0 0 rfl c c') a₂ at h1; rw [hcc', hmul1, hmul1] at h1; exact h1,
        fun a ↦ ⟨mulR c' a, by rw [hmAsc, hc'c]; exact sCupUnitR M p a⟩⟩
    refine bijComp2 hmulBij (hu₀ M p m h) fun a ↦ ?_
    rw [thomMap_apply, thomMap_apply, ← hc, thomMap_apply, ← tcCupNat]; exact
      (TopPair.singularCup_assoc K (thomPair F (bTriv B F)) (by monoidal) (by monoidal)
      (Nat.add_zero p) h (Nat.zero_add _) h _ _ _).symm }

/-- **Thom isomorphism for globally trivializable real vector bundles** (`e.baseSet = univ`). -/
theorem isThomIsoClass_of_baseSet_eq_univ {B : Type w} [TopologicalSpace B] {F : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] (he : e.baseSet = Set.univ)
    {K : Type w} [CommRing K] (M : ModuleCat.{w} K)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F E u) :
    IsThomIsoClass F E M u := by
  intro p m h; let uTriv := tpMap (e.thomPairIso ℝ he).inv (finrank ℝ F) u; have huEq : tpMap
    (e.thomPairIso ℝ he).hom (finrank ℝ F) uTriv = u :=
    (by rw [tpCompA, Iso.hom_inv_id, tpId, cId]); have huTriv : IsThomClass F (bTriv B F) uTriv :=
    (e.isThomClass_singularCohomologyMap_thomPairIso_hom_iff he).1 (huEq.symm ▸ hu); refine bijComp2
    ((isThomIsoClass_trivial F M huTriv) p m h) (bijTpIso M (e.thomPairIso ℝ he) m) fun a ↦ ?_
  have hproj : pFst (e.thomPairIso ℝ he).hom ≫ thomPairProj F (bTriv B F) = thomPairProj F E ≫ 𝟙
    (tOf B) := TopCat.ext fun (v : TotalSpace F E) ↦ by
    change thomPairProj F (bTriv B F) (pFst (e.thomPairIso ℝ he).hom v) = thomPairProj F E v;
      rw [e.thomPairIso_hom_fst_apply ℝ he v, thomPairProj_apply, thomPairProj_apply,
      e.homeomorphTrivial_apply he v]
  have hnat := thomMap_naturality (M := M) F (bTriv B F) (e.thomPairIso ℝ he).hom (𝟙 (tOf B)) hproj
    h uTriv a; rwa [tcId, cId, huEq] at hnat
section FiniteCoverGluing
attribute [local instance] TopPair.mono_toSSetPair_map_ofInclusionMap_inclusion_left
  TopPair.mono_toSSetPair_map_ofInclusionMap_inclusion_right
section OverHelpers
variable {B : Type w} [TopologicalSpace B] {F : Type w} [TopologicalSpace F] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F
  E] {K : Type w} [CommRing K]
private def tOverπ (W : Set B) : (tOver F E W).fst ⟶ tOf ↥W := tHom ⟨fun v ↦ ⟨v.1.proj, v.2⟩,
    ((FiberBundle.continuous_proj F E).comp contSub).subtype_mk _⟩

private def tOverCls {r : ℕ} (u : (pH (thomPair F E) K ((mU K)) r)) (W : Set B) :
    (pH (tOver F E W) K ((mU K)) r) :=
  tpMap (tOverM F E (subset_univ W) ≫ (thomPairOverUnivIso F E).hom) r u

private def tOverMap (M : ModuleCat.{w} K) {r : ℕ} (u : (pH (thomPair F E) K ((mU K)) r)) (W : Set
  B) (p
    m : ℕ) (h : p + r = m) : (cH (tOf ↥W) K M p) →ₗ[K] (pH (tOver F E W) K M m) :=
  (((tOver F E W).singularCup K (λ_ (mU K)).inv (ρ_ M).hom p r m h) ∘ₗ (tcMap (tOverπ (F := F) (E :=
    E) W) p).hom).flip (tOverCls u W)

private lemma tOverNat (M : ModuleCat.{w} K) {r : ℕ} (u : (pH (thomPair F E) K ((mU K)) r)) {W W' :
  Set
    B} (hsub : W ⊆ W') {p m : ℕ} (h : p + r = m) (a : (cH (tOf ↥W') K M p)) : tpMap (tOverM F E
      hsub)
    m (tOverMap M u W' p m h a) = tOverMap M u W p m h (tcMap (tHom (cInc hsub)) p a) := by
  have hfst : pFst (tOverM F E hsub) ≫ tOverπ (F := F) (E := E) W' = tOverπ (F := F) (E := E) W ≫
    tHom (cInc hsub) := TopCat.ext fun (v : π F E ⁻¹' W) ↦ by
      change tOverπ (F := F) (E := E) W' (pFst (tOverM F E hsub) v) = _;
        rw [thomPairOverMap_fst_apply]; rfl
  have hu : tpMap (tOverM F E hsub) r (tOverCls u W') = tOverCls u W := (by
    change tpMap _ r (tpMap _ r u) = _; rw [tpCompA, thomPairOverMap_comp_thomPairOverMap_assoc];
      rfl); dsimp only [tOverMap, LinearMap.flip_apply, LinearMap.comp_apply, ModuleCat.hom_ofHom];
    rw [← tpCupNat, tcCompA, hfst, ← tcCompA, hu]

private lemma bijTOverEmpty (M : ModuleCat.{w} K) {r : ℕ} (u : (pH (thomPair F E) K ((mU K)) r)) (p
  m :
    ℕ) (h : p + r = m) : Bij (tOverMap M u (∅ : Set B) p m h) := by
  let P := tOver F E (∅ : Set B); have : IsEmpty ↥(∅ : Set B) := Set.isEmpty_coe_sort.2 rfl; have :
    IsEmpty P.fst := ⟨fun v ↦ v.2⟩; have : IsEmpty P.snd := ⟨fun v ↦ v.2.1⟩; have : Subsingleton
    ((tOf ↥(∅ : Set B)).singularCohomology (mU K) K M p) := subZero
    (TauCeti.isZero_singularCohomology_of_isEmpty (mU K) K M _ p); have : Subsingleton ((pH P K M
      m))
    := subZero ((TauCeti.isZero_singularCohomology_of_isEmpty (mU K) K M P.fst m).of_iso (asIso
    (P.singularCohomologyπ (mU K) K M m))); exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0,
    Subsingleton.elim _ y⟩⟩
end OverHelpers
section GluingBody
variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid
  (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {K : Type w}
  [CommRing K]
private lemma bijTOverBase (e : Trivialization F (π F E)) [e.IsLinear ℝ] {W : Set B} (hW : W ⊆
    e.baseSet) (M : ModuleCat.{w} K) {u : (pH (thomPair F E) K ((mU K)) (finrank ℝ F))} (hu :
    IsThomClass F E u) (p m : ℕ) (h : p + finrank ℝ F = m) : Bij (tOverMap M u W p m h) := by
  let φ : tOver F E W ≅ thomPair F (bTriv ↥W F) := e.thomPairOverIso ℝ hW ≪≫ (trivialThomPairIso ↥W
    F).symm; let uTriv := tpMap φ.inv (finrank ℝ F) (tOverCls u W); have huEq : tpMap φ.hom (finrank
    ℝ F) uTriv = tOverCls u W := (by rw [tpCompA, Iso.hom_inv_id, tpId, cId])
  have huTriv : IsThomClass F (bTriv ↥W F) uTriv := by
    change IsThomClass F (bTriv ↥W F) (tpMap φ.inv (finrank ℝ F) (tpMap (tOverM F E (subset_univ W)
      ≫ (thomPairOverUnivIso F E).hom) (finrank ℝ F) u)); rw [tpCompA]; refine
      hu.singularCohomologyMap _ Subtype.val (fun b ↦ (e.continuousLinearEquivAt ℝ b.1 (hW
      b.2)).complZeroPairIso.symm) fun b ↦ ?_
    have hfib1 : fiberThomPairMap F (bTriv ↥W F) b ≫ φ.inv = (e.continuousLinearEquivAt ℝ b.1 (hW
      b.2)).complZeroPairIso.inv ≫ fiberThomPairOverMap F E b.2 := by
      change fiberThomPairMap F (bTriv ↥W F) b ≫ (trivialThomPairIso ↥W F).hom ≫ (e.thomPairOverIso
        ℝ hW).inv = _; rw [fiberThomPairMap_comp_trivialThomPairIso_hom_assoc, Iso.comp_inv_eq,
        cAssoc, Iso.eq_inv_comp, e.fiberThomPairOverMap_comp_thomPairOverIso_hom ℝ hW b.2]
    rw [← cAssoc, hfib1, cAssoc, fiberThomPairOverMap_comp_thomPairOverMap_assoc,
      fiberThomPairOverMap_comp_thomPairOverUnivIso_hom]; rfl
  refine bijComp2 ((isThomIsoClass_trivial F M huTriv) p m h) (bijTpIso M φ m) fun a ↦ ?_
  change _ = tpMap φ.hom m (thomMap F (bTriv ↥W F) M _ p m h uTriv a)
  have hproj : pFst φ.hom ≫ thomPairProj F (bTriv ↥W F) = tOverπ (F := F) (E := E) W := TopCat.ext
    fun (v : π F E ⁻¹' W) ↦ by
    change thomPairProj F (bTriv ↥W F) (pFst (trivialThomPairIso ↥W F).inv (pFst (e.thomPairOverIso
      ℝ hW).hom v)) = ⟨v.1.proj, v.2⟩; rw [e.thomPairOverIso_hom_fst_apply ℝ hW v,
      trivialThomPairIso_inv_fst_apply, thomPairProj_apply]
  rw [thomMap_apply, ← tpCupNat, huEq, tcCompA, hproj]; rfl

omit [∀ b, TopologicalSpace (E b)] [FiberBundle F E] in
private lemma zeroTOverBase (e : Trivialization F (π F E)) [e.IsLinear ℝ] {W : Set B} (hW : W ⊆
    e.baseSet) (M : ModuleCat.{w} K) {n : ℕ} (hn : n < finrank ℝ F) : IsZero ((pH (tOver F E W) K M
      n)) :=
  (isZero_singularCohomology_prodThomPair (mOf K K) M ↥W F hn).of_iso
    ((TopPair.singularCohomologyFunctor (mOf K K) K M n).mapIso (e.thomPairOverIso ℝ hW).op).symm

private def bSubIso {U V : Set B} (S : Set B) (hS : S ⊆ U ∪ V) : tOf ↥((Subtype.val : ↥(U ∪ V) → B)
    ⁻¹' S) ≅ tOf ↥S :=
  TopCat.isoOfHomeo
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hS y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp contSub).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

private def pSubIso {U V : Set B} (S : Set B) (hS : S ⊆ U ∪ V) {T_E C_E : Set ↥(π F E ⁻¹' (U ∪ V))}
    (hCS : C_E ⊆ T_E) (hT : ∀ x : ↥(π F E ⁻¹' (U ∪ V)), x ∈ T_E ↔ x.1.proj ∈ S) (hZ : ∀ x : ↥(π F E
    ⁻¹' (U ∪ V)), x ∈ C_E ↔ x ∈ T_E ∧ x.1 ∈ zeroSectionCompl F E) : TopPair.ofInclusion (X := tOf
    ↥(π F E ⁻¹' (U ∪ V))) hCS ≅ tOver F E S where
  hom := TopPair.ofHom
    (X := TopPair.ofInclusion (X := tOf ↥(π F E ⁻¹' (U ∪ V))) hCS)
    (Y := tOver F E S)
    (TopCat.ofHom (X := tOf ↥T_E) (Y := tOf ↥(π F E ⁻¹' S)) ⟨fun v ↦ ⟨v.1.1, (hT v.1).1 v.2⟩,
      (continuous_subtype_val.comp contSub).subtype_mk _⟩)
    (TopCat.ofHom (X := tOf ↥C_E) (Y := tOf ↥(π F E ⁻¹' S ∩ zeroSectionCompl F E)) ⟨fun v ↦ ⟨v.1.1,
      (hT v.1).1 (hCS v.2), ((hZ v.1).1 v.2).2⟩, (continuous_subtype_val.comp contSub).subtype_mk
      _⟩)
    (TopCat.ext fun _ ↦ rfl)
  inv := TopPair.ofHom
    (X := tOver F E S)
    (Y := TopPair.ofInclusion (X := tOf ↥(π F E ⁻¹' (U ∪ V))) hCS)
    (TopCat.ofHom (X := tOf ↥(π F E ⁻¹' S)) (Y := tOf ↥T_E) ⟨fun w ↦ ⟨⟨w.1, hS w.2⟩, (hT ⟨w.1, hS
      w.2⟩).2 w.2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩)
    (TopCat.ofHom (X := tOf ↥(π F E ⁻¹' S ∩ zeroSectionCompl F E)) (Y := tOf ↥C_E) ⟨fun w ↦ ⟨⟨w.1,
      hS w.2.1⟩, (hZ ⟨w.1, hS w.2.1⟩).2 ⟨(hT ⟨w.1, hS w.2.1⟩).2 w.2.1, w.2.2⟩⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩)
    (TopCat.ext fun _ ↦ rfl)
  hom_inv_id := TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  inv_hom_id := TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ b,
  Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] in
private lemma pSubVal {U V : Set B} (S : Set B) (hS : S ⊆ U ∪ V) {T_E C_E : Set ↥(π F E ⁻¹' (U ∪
    V))} (hCS : C_E ⊆ T_E) (hT : ∀ x : ↥(π F E ⁻¹' (U ∪ V)), x ∈ T_E ↔ x.1.proj ∈ S) (hZ : ∀ x : ↥(π
    F E ⁻¹' (U ∪ V)), x ∈ C_E ↔ x ∈ T_E ∧ x.1 ∈ zeroSectionCompl F E) (v : ↥T_E) : (pFst (pSubIso (F
    := F) (E := E) S hS hCS hT hZ).hom v).1 = v.1.1 := rfl

private def pairCupHom (M : ModuleCat.{w} K) {r : ℕ} {Q : TopPair.{w}} {YB : TopCat.{w}} (πQ : Q.fst
    ⟶ YB) (bQ : (pH Q K ((mU K)) r)) (d d' : ℕ) (hd : d + r = d') : (cH YB K M d) ⟶ (pH Q K M d') :=
  ModuleCat.ofHom (((Q.singularCup K (λ_ _).inv (ρ_ M).hom d r d' hd) ∘ₗ (tcMap πQ d).hom).flip bQ)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ b, Module ℝ (E b)] in
private lemma bijPCup (M : ModuleCat.{w} K) {r : ℕ} {u : (pH (thomPair F E) K ((mU K)) r)} {U V :
  Set B}
    (S : Set B) (hS : S ⊆ U ∪ V) {T_E C_E : Set ↥(π F E ⁻¹' (U ∪ V))} (hCS : C_E ⊆ T_E) (hT : ∀ x :
    ↥(π F E ⁻¹' (U ∪ V)), x ∈ T_E ↔ x.1.proj ∈ S) (hZ : ∀ x : ↥(π F E ⁻¹' (U ∪ V)), x ∈ C_E ↔ x ∈
    T_E ∧ x.1 ∈ zeroSectionCompl F E) (πS : (TopPair.ofInclusion (X := tOf ↥(π F E ⁻¹' (U ∪ V)))
    hCS).fst ⟶ tOf ↥((Subtype.val : ↥(U ∪ V) → B) ⁻¹' S))
    (hπS_val : ∀ v : ↥T_E, ((πS v : ↥((Subtype.val : ↥(U ∪ V) → B) ⁻¹' S)) : ↥(U ∪ V)).1 =
      v.1.1.proj)
    {PUn : TopPair.{w}}
    (bUn : PUn.singularCohomology (mU K) K (mU K) r)
    (inS : TopPair.ofInclusion (X := tOf ↥(π F E ⁻¹' (U ∪ V))) hCS ⟶ PUn)
    (hClass : tpMap inS r bUn = tpMap (pSubIso (F := F) (E := E) S hS hCS hT hZ).hom r (tOverCls u
      S))
    (d d' : ℕ) (hd : d + r = d')
    (hSBij : Bij (tOverMap M u S d d' hd)) :
    Bij (pairCupHom M πS (tpMap inS r bUn) d d' hd) := by
  let P_S := TopPair.ofInclusion (X := tOf ↥(π F E ⁻¹' (U ∪ V))) hCS; let Q_S := tOver F E S; let
    eBS := bSubIso (U := U) (V := V) S hS; let ePS : P_S ≅ Q_S := pSubIso (F := F) (E := E) S hS hCS
    hT hZ; refine bijComp3 (bijTcIso M eBS.symm d) hSBij (bijTpIso M ePS d') fun a ↦ ?_
  have hπEq : πS ≫ eBS.hom = TopPair.Hom.fst (X := P_S) (Y := Q_S) ePS.hom ≫ tOverπ (F := F) (E :=
    E) S := TopCat.ext fun v ↦ Subtype.ext <| (congrArg Subtype.val (cComp πS eBS.hom v)).trans
    ((hπS_val v).trans ((congrArg TotalSpace.proj (pSubVal S hS hCS hT hZ v)).symm.trans (congrArg
    Subtype.val (cComp (pFst ePS.hom) (tOverπ (F := F) (E := E) S) v)).symm))
  have ha0 : (tcM K M) eBS.hom d (tcMap eBS.inv d a) = a := (by
    have h2 := cHom (congrArg (fun f ↦ (tcM K M) f d) eBS.hom_inv_id) a
    dsimp only [tcM] at h2; rw [tcId, cId] at h2; exact
      (tcCompA eBS.hom eBS.inv d a).trans h2); have haEq := congrArg ((tcM K M) πS d) ha0.symm;
    rw [tcCompA, hπEq, ← tcCompA] at haEq; change (pCup P_S K M d r d' hd) (tcMap πS d a) (tpMap inS
    r bUn) = tpMap ePS.hom d' ((pCup Q_S K M d r d' hd) (tcMap (tOverπ (F := F) (E := E) S) d (tcMap
    eBS.inv d a)) (tOverCls u S)); rw [hClass, haEq, ← tpCupNat (k := K) (f := ePS.hom)]

private lemma bpDesc {A₁ A₂ B₁ B₂ C₁ C₂ : ModuleCat.{w} K} (φ₁ : A₁ ⟶ B₁) (φ₂ : A₂ ⟶ B₂) (f : A₁ ⊞
    A₂ ⟶ C₁) (g : B₁ ⊞ B₂ ⟶ C₂) (ψ : C₁ ⟶ C₂) (f₁ : A₁ ⟶ C₁) (f₂ : A₂ ⟶ C₁) (g₁ : B₁ ⟶ C₂) (g₂ : B₂
    ⟶ C₂) (hf₁ : biprod.inl ≫ f = f₁) (hf₂ : biprod.inr ≫ f = -f₂) (hg₁ : biprod.inl ≫ g = g₁) (hg₂
    : biprod.inr ≫ g = -g₂) (hc₁ : ∀ a, g₁ (φ₁ a) = ψ (f₁ a)) (hc₂ : ∀ a, g₂ (φ₂ a) = ψ (f₂ a)) :
    biprod.map φ₁ φ₂ ≫ g = f ≫ ψ :=
  biprod.hom_ext' _ _
    (by rw [biprod.inl_map_assoc, hg₁, ← cAssoc, hf₁]
        exact mcHomExt (lmExt hc₁))
    (by rw [biprod.inr_map_assoc, hg₂, ← cAssoc, hf₂, Preadditive.neg_comp]
        exact mcHomExt (lmExt fun a ↦ by
          simp only [ModuleCat.hom_neg, LinearMap.neg_apply, cComp, hc₂]))

private lemma bijFiveLem {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : ModuleCat.{w} K} {f₁ : A₁ ⟶ A₂} {f₂ : A₂ ⟶
    A₃} {f₃ : A₃ ⟶ A₄} {f₄ : A₄ ⟶ A₅} {g₁ : B₁ ⟶ B₂} {g₂ : B₂ ⟶ B₃} {g₃ : B₃ ⟶ B₄} {g₄ : B₄ ⟶ B₅}
    {wA₁ : f₁ ≫ f₂ = 0} {wA₂ : f₂ ≫ f₃ = 0} {wA₃ : f₃ ≫ f₄ = 0} {wB₁ : g₁ ≫ g₂ = 0} {wB₂ : g₂ ≫ g₃ =
    0} {wB₃ : g₃ ≫ g₄ = 0} (_hExA₁ : (ShortComplex.mk f₁ f₂ wA₁).Exact) (hExA₂ : (ShortComplex.mk f₂
    f₃ wA₂).Exact) (hExA₃ : (ShortComplex.mk f₃ f₄ wA₃).Exact) (hExB₁ : (ShortComplex.mk g₁ g₂
    wB₁).Exact) (hExB₂ : (ShortComplex.mk g₂ g₃ wB₂).Exact) (_hExB₃ : (ShortComplex.mk g₃ g₄
    wB₃).Exact) {φ₁ : A₁ ⟶ B₁} {φ₂ : A₂ ⟶ B₂} {φ₃ : A₃ ⟶ B₃} {φ₄ : A₄ ⟶ B₄} {φ₅ : A₅ ⟶ B₅} (hφ₁ :
    Function.Surjective φ₁) (hφ₂ : Bij φ₂) (hφ₄ : Bij φ₄) (hφ₅ : Function.Injective φ₅) (hc₁ : φ₁ ≫
    g₁ = f₁ ≫ φ₂) (hc₂ : φ₂ ≫ g₂ = f₂ ≫ φ₃) (hc₃ : φ₃ ≫ g₃ = f₃ ≫ φ₄) (hc₄ : φ₄ ≫ g₄ = f₄ ≫ φ₅) :
    Bij φ₃ := by
  have exactMem {X Y Z : ModuleCat.{w} K} {f : X ⟶ Y} {g : Y ⟶ Z} {w : f ≫ g = 0} (hEx :
    (ShortComplex.mk f g w).Exact) (y : Y) (hy : g y = 0) : ∃ x : X, f x = y := (by
    have hker : y ∈ LinearMap.ker g.hom := hy; rwa [← ShortComplex.Exact.moduleCat_range_eq_ker hEx]
      at hker); have appEq {X Y Z : ModuleCat.{w} K} {u : X ⟶ Y} {v : Y ⟶ Z} {u' : X ⟶ Z} (h : u ≫ v
    = u') (x : X) : v (u x) = u' x := (by simpa only [cComp] using cHom h x); refine ⟨fun a₁ a₂ haEq
    ↦ ?_, fun y ↦ ?_⟩; {
    have ha0 : φ₃ (a₁ - a₂) = 0 := (by rw [map_sub, haEq, sub_self])
    have hf3a : f₃ (a₁ - a₂) = 0 := hφ₄.1 (by
      rw [← cComp, ← hc₃, cComp, ha0, map_zero, map_zero])
    obtain ⟨c, hc_eq⟩ := exactMem hExA₂ (a₁ - a₂) hf3a; obtain ⟨b, hb⟩ := exactMem hExB₁ (φ₂ c)
      ((appEq hc₂ c).trans (by rw [cComp, hc_eq, ha0])); obtain ⟨x, rfl⟩ := hφ₁ b
    have hc : f₁ x = c := hφ₂.1 (by
      have h1 := (appEq hc₁ x).symm.trans hb
      rwa [cComp] at h1)
    have hf20 : f₂ (f₁ x) = 0 :=
      (by simpa only [cComp, ModuleCat.hom_zero, LinearMap.zero_apply] using cHom wA₁ x); exact
      sub_eq_zero.1 (hc_eq.symm.trans (hc ▸ hf20)) }; {
    obtain ⟨w, hw⟩ := hφ₄.2 (g₃ y); have hg4y : g₄ (g₃ y) = 0 :=
      (by simpa only [cComp, ModuleCat.hom_zero, LinearMap.zero_apply] using cHom wB₃ y)
    have hf4w : f₄ w = 0 := hφ₅ (by
      rw [← cComp, ← hc₄, cComp, hw, hg4y, map_zero])
    obtain ⟨a₀, ha₀⟩ := exactMem hExA₃ w hf4w; have hg3_sub : g₃ (φ₃ a₀ - y) = 0 :=
      (by rw [map_sub, appEq hc₃ a₀, cComp, ha₀, hw, sub_self]); obtain ⟨d, hd⟩ := exactMem hExB₂
      (φ₃ a₀ - y) hg3_sub; obtain ⟨c, rfl⟩ := hφ₂.2 d
    exact ⟨a₀ - f₂ c, by
      rw [map_sub, ← cComp, ← hc₂, cComp, hd, sub_sub_cancel]⟩ }

omit [FiniteDimensional ℝ F] [∀ b, Module ℝ (E b)] in
private lemma bijTOverUnionZero (M : ModuleCat.{w} K) {u : (pH (thomPair F E) K ((mU K)) (finrank ℝ
  F))}
    {U V : Set B} (hU : IsOpen U) (hV : IsOpen V) (hBijU : Bij (tOverMap M u U 0 (finrank ℝ F)
    (Nat.zero_add _))) (hBijV : Bij (tOverMap M u V 0 (finrank ℝ F) (Nat.zero_add _))) (hBijUV : Bij
    (tOverMap M u (U ∩ V) 0 (finrank ℝ F) (Nat.zero_add _))) (hZeroUV : ∀ n, n < finrank ℝ F →
    IsZero ((pH (tOver F E (U ∩ V)) K M n))) : Bij (tOverMap M u (U ∪ V) 0 (finrank ℝ F)
    (Nat.zero_add _)) := by
  let r := finrank ℝ F; let X_B := tOf ↥(U ∪ V); let U_B : Set X_B := Subtype.val ⁻¹' U; let V_B :
    Set X_B := Subtype.val ⁻¹' V; have hU_B : IsOpen U_B := hU.preimage contSub; have hV_B : IsOpen
    V_B := hV.preimage contSub; have hUV_B : U_B ∪ V_B = Set.univ := Set.eq_univ_of_forall fun x ↦
    x.2; let eU_B := bSubIso (U := U) (V := V) U subset_union_left; let eV_B := bSubIso (U := U) (V
    := V) V subset_union_right; let eUV_B : tOf ↥(U_B ∩ V_B) ≅ tOf ↥(U ∩ V) := TopCat.isoOfHomeo
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, subset_union_left y.2.1⟩, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp contSub).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hcomp {S_B : Set X_B} {S : Set B} (hS : S ⊆ U ∪ V) (eS : tOf ↥S_B ≅ tOf ↥S) (heS : ∀ x :
    ↥S_B, (eS.hom x).1 = x.1.1) : tHom (cSub S_B) = eS.hom ≫ tHom (cInc hS) := TopCat.ext fun x ↦
    Subtype.ext (heS x).symm; refine ⟨fun a₁ a₂ ha ↦ ?_, fun y ↦ ?_⟩
  · have haSub {S_B : Set X_B} {S : Set B} (hS : S ⊆ U ∪ V) (eS : tOf ↥S_B ≅ tOf ↥S) (heS : ∀ x :
      ↥S_B, (eS.hom x).1 = x.1.1) (hBijS : Bij (tOverMap M u S 0 r (Nat.zero_add r))) : (tcM K M)
      (tHom (cSub S_B)) 0 a₁ = (tcM K M) (tHom (cSub S_B)) 0 a₂ := by
      rw [hcomp hS eS heS, ← tcCompA, ← tcCompA]
      exact congrArg (tcMap eS.hom 0) (hBijS.1 (by
        rw [← tOverNat M u hS (Nat.zero_add r) a₁, ← tOverNat M u hS (Nat.zero_add r) a₂, ha]))
    apply (mcMono (mvTo (mU K) K M U_B V_B 0)).1
      (TopCat.mono_singularCohomologyMayerVietorisToBiprod_zero _ K M hU_B hV_B hUV_B)
    apply (mcMono (mcBip _ _).hom).1 inferInstance
    rw [mcBipA, mcBipA]; have hf1 := cHom (mvToFst (mU K) K M U_B V_B 0); have hf2 := cHom (mvToSnd
      (mU K) K M U_B V_B 0)
    exact Prod.ext
      (by simpa only [cComp] using (hf1 a₁).trans <|
        (haSub subset_union_left eU_B (fun _ ↦ rfl) hBijU).trans (hf1 a₂).symm)
      (by simpa only [cComp] using (hf2 a₁).trans <|
        (haSub subset_union_right eV_B (fun _ ↦ rfl) hBijV).trans (hf2 a₂).symm)
  · obtain ⟨aU, haU⟩ := hBijU.2 (tpMap (tOverM F E subset_union_left) r y); obtain ⟨aV, haV⟩ :=
      hBijV.2 (tpMap (tOverM F E subset_union_right) r y)
    have hagree : (tcM K M) (tHom (cInc inter_subset_left)) 0 aU = (tcM K M) (tHom (cInc
      inter_subset_right)) 0 aV :=
      hBijUV.1 (by
        rw [← tOverNat M u (inter_subset_left : U ∩ V ⊆ U) (Nat.zero_add r) aU, haU, ← tOverNat M u
          (inter_subset_right : U ∩ V ⊆ V) (Nat.zero_add r) aV, haV, tpCompA,
          thomPairOverMap_comp_thomPairOverMap, tpCompA, thomPairOverMap_comp_thomPairOverMap])
    let HU := (cH (tOf ↥U_B) K M 0); let HV := (cH (tOf ↥V_B) K M 0); let aU' : HU := tcMap eU_B.hom
      0
      aU; let aV' : HV := tcMap eV_B.hom 0 aV; let zB := (biprod.inl : HU ⟶ HU ⊞ HV) aU' +
      (biprod.inr : HV ⟶ HU ⊞ HV) aV'
    have hzB : mvFrom (mU K) K M U_B V_B 0 zB = 0 := by
      have hPull {S_B : Set X_B} {S : Set B} (hSB : U_B ∩ V_B ⊆ S_B) (hS : U ∩ V ⊆ S) (eS : tOf ↥S_B
        ≅ tOf ↥S) (heS : ∀ x : ↥S_B, (eS.hom x).1 = x.1.1) (xS : (cH (tOf ↥S) K M 0)) : (tcM K M)
        (tHom (cInc hSB)) 0 (tcMap eS.hom 0 xS) = tcMap eUV_B.hom 0 ((tcM K M) (tHom (cInc hS)) 0
          xS)
        := by
        have hc : tHom (cInc hSB) ≫ eS.hom = eUV_B.hom ≫ tHom (cInc hS) := TopCat.ext fun x ↦
          Subtype.ext (heS (cInc hSB x)); rw [tcCompA, hc, ← tcCompA]
      have hinl := cHom (mvInlFrom (mU K) K M U_B V_B 0) aU'; have hinr := cHom (mvInrFrom (mU K) K
        M
        U_B V_B 0) aV'; simp only [cComp, ModuleCat.hom_neg, LinearMap.neg_apply] at hinl hinr;
        rw [map_add, hinl, hinr, hPull inter_subset_left inter_subset_left eU_B (fun _ ↦ rfl) aU,
        hPull inter_subset_right inter_subset_right eV_B (fun _ ↦ rfl) aV, hagree, add_neg_cancel]
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (TopCat.singularCohomologyMayerVietoris_exact₂ (mU K) K M hU_B hV_B hUV_B 0) zB hzB; change
      mvTo (mU K) K M U_B V_B 0 a = zB at ha; have hproj := congrArg (mcBip HU HV).hom ha
    have hprojL : (mcBip HU HV).hom (mvTo (mU K) K M U_B V_B 0 a) = ((tcM K M) (tHom (cSub U_B)) 0
      a,
      (tcM K M) (tHom (cSub V_B)) 0 a) := by
      let f1 := cHom (mvToFst (mU K) K M U_B V_B 0) a; let f2 := cHom (mvToSnd (mU K) K M U_B V_B 0)
        a; rw [mcBipA]; exact Prod.ext (by simpa only [cComp] using f1)
        (by simpa only [cComp] using f2)
    have hprojR : (mcBip HU HV).hom zB = (aU', aV') := (by
      have hi1 := cHom (ModuleCat.inl_comp_biprodIsoProd_hom HU HV) aU'; have hi2 := cHom
        (ModuleCat.inr_comp_biprodIsoProd_hom HU HV) aV'; rw [cComp] at hi1 hi2; dsimp only [zB];
        rw [map_add, hi1, hi2]; simp); rw [hprojL, hprojR] at hproj
    have hInvPull {S_B : Set X_B} {S : Set B} (hS : S ⊆ U ∪ V) (eS : tOf ↥S_B ≅ tOf ↥S) (heS : ∀ y :
      ↥S, (eS.inv y).1.1 = y.1) (xS : (cH (tOf ↥S) K M 0)) (hx : (tcM K M) (tHom (cSub S_B)) 0 a =
      (tcM K M) eS.hom 0 xS) : (tcM K M) (tHom (cInc hS)) 0 a = xS := by
      have hinv : eS.inv ≫ tHom (cSub S_B) = tHom (cInc hS) := TopCat.ext fun y ↦ Subtype.ext (heS
        y); have h0 := congrArg ((tcM K M) eS.inv 0) hx; rw [tcCompA, hinv, tcCompA] at h0; have h2
        := cHom (congrArg (fun f ↦ (tcM K M) f 0) eS.inv_hom_id) xS; dsimp only [tcM] at h2
      rwa [tcId, cId, ← h0] at h2
    refine ⟨a, singularCohomology_thomPairOver_union_ext hU hV (fun n hn ↦ hZeroUV n (by omega)) ?_
      ?_⟩
    · rw [tOverNat, hInvPull subset_union_left eU_B (fun _ ↦ rfl) aU (Prod.ext_iff.1 hproj).1, haU]
    · rw [tOverNat, hInvPull subset_union_right eV_B (fun _ ↦ rfl) aV (Prod.ext_iff.1 hproj).2, haV]

omit [FiniteDimensional ℝ F] [∀ b, Module ℝ (E b)] in
private lemma bijTOverUnionSucc (M : ModuleCat.{w} K) {u : (pH (thomPair F E) K ((mU K)) (finrank ℝ
  F))}
    {U V : Set B} (hU : IsOpen U) (hV : IsOpen V) (hBijU : ∀ p m h, Bij (tOverMap M u U p m h))
    (hBijV : ∀ p m h, Bij (tOverMap M u V p m h)) (hBijUV : ∀ p m h, Bij (tOverMap M u (U ∩ V) p m
    h)) (q : ℕ) : Bij (tOverMap M u (U ∪ V) (q + 1) (q + 1 + finrank ℝ F) rfl) := by
  let r := finrank ℝ F; let X_B := tOf ↥(U ∪ V); let U_B : Set X_B := Subtype.val ⁻¹' U; let V_B :
    Set X_B := Subtype.val ⁻¹' V; have hU_B : IsOpen U_B := hU.preimage contSub; have hV_B : IsOpen
    V_B := hV.preimage contSub; have hUV_B : U_B ∪ V_B = Set.univ := Set.eq_univ_of_forall fun x ↦
    x.2; let X_E : TopCat.{w} := tOf ↥(π F E ⁻¹' (U ∪ V)); let πUV : X_E ⟶ X_B := tOverπ (U ∪ V);
    let U_E : Set X_E := πUV ⁻¹' U_B; let V_E : Set X_E := πUV ⁻¹' V_B; have hU_E : IsOpen U_E :=
    hU_B.preimage πUV.hom.continuous; have hV_E : IsOpen V_E := hV_B.preimage πUV.hom.continuous;
    have hUV_E : U_E ∪ V_E = Set.univ := Set.eq_univ_of_forall fun v ↦ v.2; let Z_E : Set X_E :=
    Subtype.val ⁻¹' zeroSectionCompl F E; let A_E : Set X_E := U_E ∩ Z_E; let B_E : Set X_E := V_E ∩
    Z_E; let hAU_E : A_E ⊆ U_E := inter_subset_left; let hBV_E : B_E ⊆ V_E := inter_subset_left;
    have hU_EU : IsOpen ((↑) ⁻¹' U_E : Set ↥(U_E ∪ V_E)) := hU_E.preimage contSub; have hV_EV :
    IsOpen ((↑) ⁻¹' V_E : Set ↥(U_E ∪ V_E)) := hV_E.preimage contSub
  have hA_EA : IsOpen ((↑) ⁻¹' A_E : Set ↥(A_E ∪ B_E)) := by
    convert hU_E.preimage (contSub : Continuous ((↑) : ↥(A_E ∪ B_E) → X_E)) using 1
    ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.2.elim And.right And.right⟩⟩
  have hB_EB : IsOpen ((↑) ⁻¹' B_E : Set ↥(A_E ∪ B_E)) := by
    convert hV_E.preimage (contSub : Continuous ((↑) : ↥(A_E ∪ B_E) → X_E)) using 1
    ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.2.elim And.right And.right⟩⟩
  have hUnionT (x : X_E) : x ∈ U_E ∪ V_E ↔ x.1.proj ∈ U ∪ V := Iff.rfl; have hUnionZ (x : X_E) : x ∈
    A_E ∪ B_E ↔ x ∈ U_E ∪ V_E ∧ x.1 ∈ zeroSectionCompl F E := ⟨fun h ↦ h.elim (fun hx ↦ ⟨Or.inl
    hx.1, hx.2⟩) (fun hx ↦ ⟨Or.inr hx.1, hx.2⟩), fun ⟨h, hz⟩ ↦ h.elim (fun hx ↦ Or.inl ⟨hx, hz⟩)
    (fun hx ↦ Or.inr ⟨hx, hz⟩)⟩; let pInc {S_T C_S T_T C_T : Set X_E} (hCS : C_S ⊆ T_T) (hST : C_T ⊆
    S_T) (hinc : T_T ⊆ S_T) (hC : C_S ⊆ C_T) : tpInc hCS ⟶ tpInc hST := TopPair.ofInclusionMap hCS
    hST (cInc hinc) fun _ hx ↦ hC hx; let iUn := pSubIso (F := F) (E := E) (U := U) (V := V) (U ∪ V)
    (subset_refl _) (Set.union_subset_union hAU_E hBV_E) hUnionT hUnionZ; let PUn := tpInc
    (Set.union_subset_union hAU_E hBV_E); let P_U := tpInc hAU_E; let P_V := tpInc hBV_E; let P_UV
    := tpInc (Set.inter_subset_inter hAU_E hBV_E); let bUn := tpMap iUn.hom r (tOverCls u (U ∪ V));
    let inlP : P_U ⟶ PUn := pInc hAU_E _ subset_union_left subset_union_left; let inrP : P_V ⟶ PUn
    := pInc hBV_E _ subset_union_right subset_union_right; let iUV_U : P_UV ⟶ P_U := pInc _ hAU_E
    inter_subset_left inter_subset_left; let iUV_V : P_UV ⟶ P_V := pInc _ hBV_E inter_subset_right
    inter_subset_right; let πUn : PUn.fst ⟶ X_B := tHom (cSub (U_E ∪ V_E)) ≫ πUV; let π_sub (T_B :
    Set X_B) : tOf ↥(πUV ⁻¹' T_B) ⟶ tOf ↥T_B := tHom ⟨fun v ↦ ⟨πUV v.1, v.2⟩,
    (πUV.hom.continuous.comp contSub).subtype_mk _⟩; let ψUn := pairCupHom M πUn bUn; let ψ_U :=
    pairCupHom M (π_sub U_B) (tpMap inlP r bUn); let ψ_V := pairCupHom M (π_sub V_B) (tpMap inrP r
    bUn); let ψ_UV := pairCupHom M (π_sub (U_B ∩ V_B)) (tpMap (TopCat.interToUnionMap hAU_E hBV_E) r
    bUn)
  have hClass_of (S : Set B) (hS : S ⊆ U ∪ V) {T_E C_E : Set X_E} (hCS : C_E ⊆ T_E) (hT : ∀ x : X_E,
    x ∈ T_E ↔ x.1.proj ∈ S) (hZ : ∀ x : X_E, x ∈ C_E ↔ x ∈ T_E ∧ x.1 ∈ zeroSectionCompl F E) (inS :
    tpInc hCS ⟶ PUn) (hinS : ∀ v : ↥T_E, (pFst inS v).1 = v.1) : tpMap inS r bUn = tpMap (pSubIso (F
    := F) (E := E) S hS hCS hT hZ).hom r (tOverCls u S) := by
    have hinS_eq : inS ≫ iUn.hom = (pSubIso (F := F) (E := E) S hS hCS hT hZ).hom ≫ tOverM F E hS :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ Subtype.ext (by
        rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, cComp, cComp]; have hR1 := congrArg
          Subtype.val (thomPairOverMap_fst_apply (F := F) (E := E) hS (pFst (pSubIso (F := F) (E :=
          E) S hS hCS hT hZ).hom v))
        exact (congrArg Subtype.val (hinS v)).trans hR1.symm))
    change tpMap inS r (tpMap iUn.hom r (tOverCls u (U ∪ V))) = _; rw [tpCompA, hinS_eq, ← tpCompA];
      congr 1; change tpMap (tOverM F E hS) r (tpMap _ r u) = _; rw [tpCompA,
      thomPairOverMap_comp_thomPairOverMap_assoc]; rfl
  have hUV_Z (x : X_E) : x ∈ A_E ∩ B_E ↔ x ∈ U_E ∩ V_E ∧ x.1 ∈ zeroSectionCompl F E := ⟨fun ⟨h1, h2⟩
    ↦ ⟨⟨h1.1, h2.1⟩, h1.2⟩, fun ⟨⟨h1, h2⟩, hz⟩ ↦ ⟨⟨h1, hz⟩, ⟨h2, hz⟩⟩⟩; have hbSub (S : Set B) (hS :
    S ⊆ U ∪ V) {T_E C_E : Set X_E} (hCS : C_E ⊆ T_E) (hT : ∀ x : X_E, x ∈ T_E ↔ x.1.proj ∈ S) (hZ :
    ∀ x : X_E, x ∈ C_E ↔ x ∈ T_E ∧ x.1 ∈ zeroSectionCompl F E) (πS : (tpInc hCS).fst ⟶ tOf
    ↥((Subtype.val : ↥(U ∪ V) → B) ⁻¹' S)) (hπS : ∀ v : ↥T_E, ((πS v : _) : X_B).1 = v.1.1.proj)
    (inS : tpInc hCS ⟶ PUn) (hinS : ∀ v : ↥T_E, (pFst inS v).1 = v.1) (hSBij : ∀ d d' hd, Bij
    (tOverMap M u S d d' hd)) (d d' : ℕ) (hd : d + r = d') : Bij (pairCupHom M πS (tpMap inS r bUn)
    d d' hd) := bijPCup M S hS hCS hT hZ πS hπS bUn inS (hClass_of S hS hCS hT hZ inS hinS) d d' hd
    (hSBij d d' hd); have pIncFst {S_T C_S T_T C_T : Set X_E} (hCS : C_S ⊆ T_T) (hST : C_T ⊆ S_T)
    (hinc : T_T ⊆ S_T) (hC : C_S ⊆ C_T) (v : ↥T_T) : (pFst (pInc hCS hST hinc hC) v).1 = v.1 :=
    (by dsimp [pInc]; rw [TopPair.ofInclusionMap_fst_apply]; rfl); have hbU := hbSub U
    subset_union_left hAU_E (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (π_sub U_B) (fun _ ↦ rfl) inlP
    (pIncFst _ _ _ _) hBijU; have hbV := hbSub V subset_union_right hBV_E (fun _ ↦ Iff.rfl) (fun _ ↦
    Iff.rfl) (π_sub V_B) (fun _ ↦ rfl) inrP (pIncFst _ _ _ _) hBijV; have hbUV := hbSub (U ∩ V)
    (inter_subset_left.trans subset_union_left) (Set.inter_subset_inter hAU_E hBV_E) (fun _ ↦
    Iff.rfl) hUV_Z (π_sub (U_B ∩ V_B)) (fun _ ↦ rfl) (TopCat.interToUnionMap hAU_E hBV_E) (fun _ ↦
    by rw [TopPair.ofInclusionMap_fst_apply]; rfl) hBijUV
  suffices hbUn : Bij (ψUn (q + 1) (q + 1 + r) rfl) by
    refine bijComp2 hbUn (bijTpIso M iUn.symm (q + 1 + r)) fun a ↦ ?_
    change _ = tpMap iUn.inv (q + 1 + r) ((pCup PUn K M (q + 1) r (q + 1 + r) rfl) (tcMap πUn (q +
      1)
      a) (tpMap iUn.hom r (tOverCls u (U ∪ V)))); rw [← tpCupNat (k := K) (f := iUn.inv), tpCompA,
      Iso.inv_hom_id, tpId, cId, tcCompA]
    have hπ : pFst iUn.inv ≫ πUn = tOverπ (U ∪ V) := by
      have hπHom : pFst iUn.hom ≫ tOverπ (U ∪ V) = πUn := TopCat.ext fun _ ↦ rfl; rw [← hπHom, ←
        cAssoc, ← TopPair.Hom.fst_comp, Iso.inv_hom_id, TopPair.Hom.fst_id, Category.id_comp]
    rw [hπ]; rfl
  let ψBp (d d' : ℕ) (hd : d + r = d') := biprod.map (ψ_U d d' hd) (ψ_V d d' hd)
  have hbBp (d d' : ℕ) (hd : d + r = d') : Bij (ψBp d d' hd) := by
    have : IsIso (ψ_U d d' hd) := (cIsoBij _).2 (hbU d d' hd); have : IsIso (ψ_V d d' hd) :=
      (cIsoBij _).2 (hbV d d' hd); let bIso : _ ≅ _ := biprod.mapIso (asIso (ψ_U d d' hd)) (asIso
      (ψ_V d d' hd)); exact (cIsoBij (ψBp d d' hd)).1 (inferInstance : IsIso bIso.hom)
  let f2 := TopCat.singularCohomologyMayerVietorisδ (mU K) K M hU_B hV_B hUV_B q (q + 1) rfl; let f3
    := mvTo (mU K) K M U_B V_B (q + 1); let g2 := TopCat.singularCohomologyPairMayerVietorisδ (mU K)
      K
    M hAU_E hBV_E hU_EU hV_EV hA_EA hB_EB (q + r) (q + 1 + r) (Nat.add_right_comm q 1 r).symm; let
    g3 := mvpTo (mU K) K M hAU_E hBV_E (q + 1 + r)
  have hCupNat {P₁ P₂ : TopPair.{w}} {B₁ B₂ : TopCat.{w}} (π₁ : P₁.fst ⟶ B₁) (π₂ : P₂.fst ⟶ B₂) (b₂
    : (pH (P₂) K ((mU K)) r)) (fP : P₁ ⟶ P₂) (fB : B₁ ⟶ B₂) (hSq : pFst fP ≫ π₂ = π₁ ≫ fB) (d d' :
      ℕ) (hd
    : d + r = d') (a : (cH (B₂) K M d)) : tpMap fP d' (pairCupHom M π₂ b₂ d d' hd a) = pairCupHom M
      π₁
    (tpMap fP r b₂) d d' hd ((tcM K M) fB d a) := by
    have h1 := (tpCupNat (k := K) fP (λ_ (mU K)).inv (ρ_ M).hom d r d' hd ((tcM K M) π₂ d a)
      b₂).symm;
      have h2 : (tcM K M) (pFst fP) d ((tcM K M) π₂ d a) = (tcM K M) π₁ d ((tcM K M) fB d a) :=
        (tcCompA
      (pFst fP) π₂ d a).trans (hSq ▸ (tcCompA π₁ fB d a).symm); exact h1.trans (congrArg (fun x ↦
      (pCup (P₁) K M d r d' hd) x (tpMap fP r b₂)) h2)
  have hiUV_comp {C_E T_E : Set X_E} (hCS : C_E ⊆ T_E) (i1 : P_UV ⟶ tpInc hCS) (i2 : tpInc hCS ⟶
    PUn) (hi1 : ∀ v : ↥(U_E ∩ V_E), (pFst i1 v).1 = v.1) (hi2 : ∀ w : ↥T_E, (pFst i2 w).1 = w.1) :
    i1 ≫ i2 = TopCat.interToUnionMap hAU_E hBV_E :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ Subtype.ext (by
      rw [TopPair.Hom.fst_comp, cComp]; have h3 := TopPair.ofInclusionMap_fst_apply (hst :=
        Set.inter_subset_inter hAU_E hBV_E) (hst' := Set.union_subset_union hAU_E hBV_E) (cInc
        (inter_subset_left.trans subset_union_left)) (fun _ hx ↦ subset_union_left hx.1) v
      exact (hi2 (pFst i1 v)).trans ((hi1 v).trans (congrArg Subtype.val h3).symm)))
  have hSqUV {S_B : Set X_B} {C_E : Set X_E} {hCT : C_E ⊆ πUV ⁻¹' S_B} (hsub : U_B ∩ V_B ⊆ S_B) (iS
    : P_UV ⟶ tpInc hCT) (hiS : ∀ v : ↥(U_E ∩ V_E), (pFst iS v).1 = v.1) : pFst iS ≫ π_sub S_B =
    π_sub (U_B ∩ V_B) ≫ tHom (cInc hsub) := TopCat.ext fun v ↦ Subtype.ext ((congrArg Subtype.val
    (cComp (pFst iS) (π_sub S_B) v)).trans ((congrArg πUV (hiS v)).trans (congrArg Subtype.val
    (cComp (π_sub (U_B ∩ V_B)) (tHom (cInc hsub)) v)).symm))
  have hcomm1 (d d' : ℕ) (hd : d + r = d') : ψBp d d' hd ≫ mvpFrom (mU K) K M hAU_E hBV_E d' =
    mvFrom
    (mU K) K M U_B V_B d ≫ ψ_UV d d' hd := by
    let iB_L : tOf ↥(U_B ∩ V_B) ⟶ tOf ↥U_B := tHom (cInc inter_subset_left); let iB_R : tOf ↥(U_B ∩
      V_B) ⟶ tOf ↥V_B := tHom (cInc inter_subset_right)
    have hLeg {B_S : Set X_B} {C_E : Set X_E} {hCT : C_E ⊆ πUV ⁻¹' B_S} (hsub : U_B ∩ V_B ⊆ B_S) (i1
      : P_UV ⟶ tpInc hCT) (i2 : tpInc hCT ⟶ PUn) (hi1 : ∀ v : ↥(U_E ∩ V_E), (pFst i1 v).1 = v.1)
      (hi2 : ∀ w : ↥(πUV ⁻¹' B_S), (pFst i2 w).1 = w.1) (a : (cH (tOf ↥B_S) K M d)) : (tpM K M) i1
        d'
      (pairCupHom M (π_sub B_S) (tpMap i2 r bUn) d d' hd a) = ψ_UV d d' hd ((tcM K M) (tHom (cInc
      hsub)) d a) := (by
      dsimp only [tpM, tcM]
      rw [hCupNat (π_sub (U_B ∩ V_B)) (π_sub B_S) (tpMap i2 r bUn) i1 _ (hSqUV hsub i1 hi1) d d' hd
        a, tpCompA, hiUV_comp hCT i1 i2 hi1 hi2]); exact bpDesc (ψ_U d d' hd) (ψ_V d d' hd) (mvFrom
      (mU K) K M U_B V_B d) (mvpFrom (mU K) K M hAU_E hBV_E d') (ψ_UV d d' hd) ((tcM K M) iB_L d)
      ((tcM K M) iB_R d) ((tpM K M) iUV_U d') ((tpM K M) iUV_V d') (mvInlFrom (mU K) K M U_B V_B d)
      (mvInrFrom (mU K) K M U_B V_B d) (TopCat.inl_singularCohomologyPairMayerVietorisFromBiprod
      (mU K) K M hAU_E hBV_E d') (TopCat.inr_singularCohomologyPairMayerVietorisFromBiprod (mU K) K
        M
      hAU_E hBV_E d') (hLeg inter_subset_left iUV_U inlP (pIncFst _ _ _ _) (pIncFst _ _ _ _)) (hLeg
      inter_subset_right iUV_V inrP (pIncFst _ _ _ _) (pIncFst _ _ _ _))
  have hcomm2 : ψ_UV q (q + r) rfl ≫ g2 = f2 ≫ ψUn (q + 1) (q + 1 + r) rfl := mcHomExt <| lmExt fun
    a ↦ by
      rw [mcComp, mcComp]; have hδCup := TopCat.singularCohomologyPairMayerVietorisδ_singularCup (R
        := (mU K)) K hU_E hV_E hUV_E hAU_E hBV_E hA_EA hB_EB (λ_ _).inv (ρ_ M).hom (p := q) (q := r)
        (n := q + r) (p' := q + 1) (m := q + 1 + r) rfl rfl (Nat.add_right_comm q 1 r).symm rfl
        (tcMap (π_sub (U_B ∩ V_B)) q a) bUn; let δE := TopCat.singularCohomologyMayerVietorisδ (mU
          K)
        K M hU_E hV_E hUV_E q (q + 1) rfl; have hnatδ := cHom
        (TopCat.singularCohomologyMayerVietorisδ_naturality (R := (mU K)) (k := K) (M := M) hU_E
          hV_E
        hUV_E hU_B hV_B hUV_B πUV (fun _ hx ↦ hx) (fun _ hx ↦ hx) q (q + 1) rfl) a; have h1 : δE
        ((tcM K M) (π_sub (U_B ∩ V_B)) q a) = (tcM K M) πUV (q + 1) (f2 a) := (cComp ((tcM K M)
          (π_sub
        (U_B ∩ V_B)) q) δE a).symm.trans (hnatδ.symm.trans (cComp f2 ((tcM K M) πUV (q + 1)) a));
        have hArg : (tcM K M) (tHom (cSub (U_E ∪ V_E))) (q + 1) (δE ((tcM K M) (π_sub (U_B ∩ V_B)) q
        a)) = (tcM K M) πUn (q + 1) (f2 a) := (congrArg ((tcM K M) (tHom (cSub (U_E ∪ V_E))) (q +
          1))
        h1).trans (tcCompA _ πUV (q + 1) (f2 a)); exact hδCup.trans (congrArg (fun x ↦
        (pCup PUn K M (q + 1) r (q + 1 + r) rfl) x bUn) hArg)
  have hcomm3 : ψUn (q + 1) (q + 1 + r) rfl ≫ g3 = f3 ≫ ψBp (q + 1) (q + 1 + r) rfl := by
    have hSide {B_S : Set X_B} {C_E : Set X_E} {hCT : C_E ⊆ πUV ⁻¹' B_S} (inS : tpInc hCT ⟶ PUn)
      (hinS : ∀ v : ↥(πUV ⁻¹' B_S), (pFst inS v).1 = v.1) (hπS : ∀ v : ↥(πUV ⁻¹' B_S), ((π_sub B_S v
      : _) : X_B).1 = v.1.1.proj) {projP : ((pH P_U K M (q + 1 + r)) ⊞ (pH P_V K M (q + 1 + r))) ⟶
      (pH (tpInc hCT) K M (q + 1 + r))} {projB : ((cH (tOf ↥U_B) K M (q + 1)) ⊞
      (cH (tOf ↥V_B) K M (q + 1))) ⟶ (cH (tOf ↥B_S) K M (q + 1))} (hg3p : g3 ≫ projP = (tpM K M) inS
        (q
      + 1 + r)) (hf3p : f3 ≫ projB = (tcM K M) (tHom (cSub B_S)) (q + 1)) (hbp : ψBp (q + 1) (q + 1
        +
      r) rfl ≫ projP = projB ≫ pairCupHom M (π_sub B_S) (tpMap inS r bUn) (q + 1) (q + 1 + r) rfl) :
      (ψUn (q + 1) (q + 1 + r) rfl ≫ g3) ≫ projP = (f3 ≫ ψBp (q + 1) (q + 1 + r) rfl) ≫ projP := by
      have hSqS : pFst inS ≫ πUn = π_sub B_S ≫ tHom (cSub B_S) := TopCat.ext fun v ↦ Subtype.ext <|
        (congrArg Subtype.val ((cComp (pFst inS) πUn v).trans (cComp (tHom (cSub (U_E ∪ V_E))) πUV
        (pFst inS v)))).trans ((congrArg (fun x : X_E ↦ x.1.proj) (hinS v)).trans (hπS v).symm)
      have hL : (ψUn (q + 1) (q + 1 + r) rfl ≫ g3) ≫ projP = (tcM K M) (tHom (cSub B_S)) (q + 1) ≫
        pairCupHom M (π_sub B_S) (tpMap inS r bUn) (q + 1) (q + 1 + r) rfl := (by
        rw [cAssoc, hg3p]; exact mcHomExt <| lmExt fun x ↦ hCupNat (π_sub B_S) πUn bUn inS (tHom
          (cSub B_S)) hSqS (q + 1) (q + 1 + r) rfl x); have hR : (f3 ≫ ψBp (q + 1) (q + 1 + r) rfl)
        ≫ projP = (tcM K M) (tHom (cSub B_S)) (q + 1) ≫ pairCupHom M (π_sub B_S) (tpMap inS r bUn)
          (q
        + 1) (q + 1 + r) rfl := (by rw [cAssoc, hbp, ← cAssoc, hf3p]); exact hL.trans hR.symm
    exact biprod.hom_ext _ _ (hSide inlP (pIncFst _ _ _ _) (fun _ ↦ rfl)
      (TopCat.singularCohomologyPairMayerVietorisToBiprod_fst (mU K) K M hAU_E hBV_E (q + 1 + r))
      (mvToFst (mU K) K M U_B V_B (q + 1)) (biprod.map_fst _ _)) (hSide inrP (pIncFst _ _ _ _) (fun
        _
      ↦ rfl) (TopCat.singularCohomologyPairMayerVietorisToBiprod_snd (mU K) K M hAU_E hBV_E (q + 1 +
      r)) (mvToSnd (mU K) K M U_B V_B (q + 1)) (biprod.map_snd _ _))
  exact bijFiveLem (TopCat.singularCohomologyMayerVietoris_exact₃ (mU K) K M hU_B hV_B hUV_B q (q +
    1) rfl) (TopCat.singularCohomologyMayerVietoris_exact₁ (mU K) K M hU_B hV_B hUV_B q (q + 1) rfl)
    (TopCat.singularCohomologyMayerVietoris_exact₂ (mU K) K M hU_B hV_B hUV_B (q + 1))
    (TopCat.singularCohomologyPairMayerVietoris_exact₃ (mU K) K M hAU_E hBV_E hU_EU hV_EV hA_EA
      hB_EB
    (q + r) (q + 1 + r) (Nat.add_right_comm q 1 r).symm)
    (TopCat.singularCohomologyPairMayerVietoris_exact₁ (mU K) K M hAU_E hBV_E hU_EU hV_EV hA_EA
      hB_EB
    (q + r) (q + 1 + r) (Nat.add_right_comm q 1 r).symm)
    (TopCat.singularCohomologyPairMayerVietoris_exact₂ (mU K) K M hAU_E hBV_E hU_EU hV_EV hA_EA
      hB_EB
    (q + 1 + r)) (hbBp q (q + r) rfl).2 (hbUV q (q + r) rfl) (hbBp (q + 1) (q + 1 + r) rfl) (hbUV (q
    + 1) (q + 1 + r) rfl).1 (hcomm1 q (q + r) rfl) hcomm2 hcomm3 (hcomm1 (q + 1) (q + 1 + r) rfl)

omit [FiniteDimensional ℝ F] [∀ b, Module ℝ (E b)] in
private lemma bijTOverUnion (M : ModuleCat.{w} K) {u : (pH (thomPair F E) K ((mU K)) (finrank ℝ F))}
  {U
    V : Set B} (hU : IsOpen U) (hV : IsOpen V) (hBijU : ∀ p m h, Bij (tOverMap M u U p m h)) (hBijV
    : ∀ p m h, Bij (tOverMap M u V p m h)) (hBijUV : ∀ p m h, Bij (tOverMap M u (U ∩ V) p m h))
    (hZeroUV : ∀ n, n < finrank ℝ F → IsZero ((pH (tOver F E (U ∩ V)) K M n))) (p m : ℕ) (h : p +
    finrank ℝ F = m) : Bij (tOverMap M u (U ∪ V) p m h) := by
  cases p with
  | zero =>
    have hm : finrank ℝ F = m := (Nat.zero_add _).symm.trans h; subst hm; exact bijTOverUnionZero M
      hU hV (hBijU 0 _ (Nat.zero_add _)) (hBijV 0 _ (Nat.zero_add _)) (hBijUV 0 _ (Nat.zero_add _))
      hZeroUV
  | succ q => subst h; exact bijTOverUnionSucc M hU hV hBijU hBijV hBijUV q
end GluingBody
/-- **Thom isomorphism over a finite trivializing open cover** of the base space `B`. -/
theorem isThomIsoClass_of_finite_trivializing_cover {B : Type w} [TopologicalSpace B]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    {ι : Type*} (s : Finset ι) {W : ι → Set B}
    (hWo : ∀ i ∈ s, IsOpen (W i))
    (hWe : ∀ i ∈ s, ∃ (e : Trivialization F (π F E)) (_ : e.IsLinear ℝ), W i ⊆ e.baseSet)
    (hWcov : (⋃ i ∈ s, W i) = Set.univ)
    {K : Type w} [CommRing K] (M : ModuleCat.{w} K)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F E u) :
    IsThomIsoClass F E M u := by
  have hBiUnion : ∀ (t : Finset ι), (∀ i ∈ t, IsOpen (W i)) → (∀ i ∈ t, ∃ (e : Trivialization F (π F
    E)) (_ : e.IsLinear ℝ), W i ⊆ e.baseSet) → ∀ p m (h : p + finrank ℝ F = m), Bij (tOverMap M u (⋃
    i ∈ t, W i) p m h) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ _ p m h; have hEmpty : (⋃ i ∈ (∅ : Finset ι), W i) = ∅ := (by simp); rw [hEmpty];
        exact bijTOverEmpty M u p m h
    | insert a t' _ ih =>
      intro hto hte p m h; have ha_mem : a ∈ insert a t' := Finset.mem_insert_self a t'; have ht_mem
        (i : ι) (hi : i ∈ t') : i ∈ insert a t' := Finset.mem_insert_of_mem hi; let U := ⋃ i ∈ t', W
        i; let V := W a; have hUo : IsOpen U := isOpen_iUnion fun i ↦ isOpen_iUnion fun hi ↦ hto i
        (ht_mem i hi); obtain ⟨e, heLin, hVa⟩ := hte a ha_mem; have hBijUV := bijTOverUnion M hUo
        (hto a ha_mem) (ih (fun i hi ↦ hto i (ht_mem i hi)) (fun i hi ↦ hte i (ht_mem i hi))) (fun
        p' m' h' ↦ bijTOverBase e hVa M hu p' m' h') (fun p' m' h' ↦ bijTOverBase e
        (inter_subset_right.trans hVa) M hu p' m' h') (fun n hn ↦ zeroTOverBase e
        (inter_subset_right.trans hVa) M hn) p m h; exact
        (by rw [Finset.set_biUnion_insert, union_comm] : (⋃ i ∈ insert a t', W i) = U ∪ V) ▸ hBijUV
  intro p m h; let eB : tOf ↥(Set.univ : Set B) ≅ tOf B := TopCat.isoOfHomeo (Homeomorph.Set.univ
    B); let eP : tOver F E Set.univ ≅ thomPair F E := thomPairOverUnivIso F E; have hUnivBij : Bij
    (tOverMap M u Set.univ p m h) := hWcov ▸ hBiUnion s hWo hWe p m h; refine bijComp3 (bijTcIso M
    eB p) hUnivBij (bijTpIso M eP.symm m) fun a ↦ ?_
  change thomMap F E M (finrank ℝ F) p m h u a = tpMap eP.inv m ((tOver F E Set.univ).singularCup _
    _ _ _ _ _ _ (tcMap (tOverπ (F := F) (E := E) Set.univ) p (tcMap eB.hom p a)) (tOverCls u
    Set.univ))
  have hproj : pFst eP.inv ≫ tOverπ (F := F) (E := E) Set.univ ≫ eB.hom = thomPairProj F E :=
    TopCat.ext fun v ↦ by
    rw [cComp, cComp]; dsimp only [eP, eB]; erw [thomPairOverUnivIso_inv_fst_apply F E (v :
      TotalSpace F E), thomPairProj_apply]; rfl
  have huUniv : tpMap eP.inv (finrank ℝ F) (tOverCls u Set.univ) = u := by
    change tpMap eP.inv _ (tpMap (tOverM F E (subset_refl _) ≫ eP.hom) _ u) = u;
      rw [thomPairOverMap_self, Category.id_comp, tpCompA, Iso.inv_hom_id, tpId, cId]
  rw [thomMap_apply, ← tpCupNat, tcCompA, tcCompA, cAssoc, hproj, huUniv]; rfl

/-- **Thom isomorphism over a compact base space** `B` for any finite-rank real vector bundle. -/
theorem isThomIsoClass_of_compactSpace {B : Type w} [TopologicalSpace B] [CompactSpace B]
    (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {K : Type w} [CommRing K] (M : ModuleCat.{w} K)
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F E u) :
    IsThomIsoClass F E M u := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun b : B ↦ (trivializationAt F E
    b).baseSet) (fun b ↦ (trivializationAt F E b).open_baseSet) (fun b _ ↦ mem_iUnion.2 ⟨b,
    mem_baseSet_trivializationAt F E b⟩); exact isThomIsoClass_of_finite_trivializing_cover s (fun b
    _ ↦ (trivializationAt F E b).open_baseSet) (fun b _ ↦ ⟨trivializationAt F E b, inferInstance,
    subset_refl _⟩) (subset_antisymm (subset_univ _) hs) M hu
end FiniteCoverGluing
end ProductThomIsomorphism
end AlgebraicTopology
end
end
