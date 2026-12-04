module

public import PaperLib.AlgebraicGeometry.Sites.SmallNisnevich
public import PaperLib.AlgebraicGeometry.Sites.Syntomic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.RingTheory.Etale.StandardEtale
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
public import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
public import TauCeti.CategoryTheory.Sites.Continuous

import TauCeti.RingTheory.Etale.AdjoinRoot

/-!
# Small Structure Sheaves, Roots of Unity, and the Kummer Short Exact Sequence

For a scheme $S$ and an integer $n \ge 0$, this module restricts the big structure sheaf
$\mathcal{O}$, the additive and multiplicative group sheaves $\mathbb{G}_a$ and $\mathbb{G}_m$, the
$n$-th power endomorphism $(-)^n : \mathbb{G}_m \to \mathbb{G}_m$, and the roots-of-unity sheaf
$\mu_n$ from $(\mathrm{Sch}/S, \tau_{\mathrm{fpqc}}/S)$ to $(S_{\text{ét}}, \tau_{\text{ét}})$ and
$(S_{\text{ét}}, \tau_{\mathrm{Nis}})$, proves unconditional syntomic/fppf local surjectivity of
$(-)^n$ for $n \ge 1$, and establishes the Kummer short exact sequence on $S_{\text{ét}}$ when
$n \in \Gamma(S, \mathcal{O}_S)^\times$ together with its long exact cohomology sequence and
characteristic-$p$ sharpness witnesses.

## Main declarations

- `AlgebraicGeometry.Scheme.instIsContinuousForgetSmallEtaleFpqcOver`,
  `AlgebraicGeometry.Scheme.instIsContinuousForgetSmallNisnevichFpqcOver`: continuity of
  `Etale.forget S` into `fpqcTopology.over S` for `S.smallEtaleTopology` and
  `S.smallNisnevichTopology`.
- `AlgebraicGeometry.Scheme.smallEtaleStructureSheaf`,
  `AlgebraicGeometry.Scheme.smallNisnevichStructureSheaf`, `AlgebraicGeometry.Scheme.smallEtaleGa`,
  `AlgebraicGeometry.Scheme.smallNisnevichGa`, `AlgebraicGeometry.Scheme.smallEtaleGm`,
  `AlgebraicGeometry.Scheme.smallNisnevichGm`, `AlgebraicGeometry.Scheme.smallEtalePowHom`,
  `AlgebraicGeometry.Scheme.smallNisnevichPowHom`, `AlgebraicGeometry.Scheme.smallEtaleMu`,
  `AlgebraicGeometry.Scheme.smallNisnevichMu`, `AlgebraicGeometry.Scheme.smallEtaleMuToGm`,
  `AlgebraicGeometry.Scheme.smallNisnevichMuToGm`: small structure and group sheaves.
- `AlgebraicGeometry.Scheme.smallEtaleStructureSheafGammaIso`,
  `AlgebraicGeometry.Scheme.smallNisnevichStructureSheafGammaIso`,
  `AlgebraicGeometry.Scheme.smallEtaleGmH0AddEquiv`,
  `AlgebraicGeometry.Scheme.smallEtaleMuH0AddEquiv`,
  `AlgebraicGeometry.Scheme.isLimitSmallEtaleMuKernelFork`,
  `AlgebraicGeometry.Scheme.isLimitSmallNisnevichMuKernelFork`: global sections isomorphisms and
  categorical kernel forks for $\mu_n \hookrightarrow \mathbb{G}_m$.
- `Polynomial.adjoinRootPowSubUnit`, `Polynomial.isStandardEtale_adjoinRoot_X_pow_sub_C`,
  `AlgebraicGeometry.Scheme.isLocallySurjective_syntomicOver_powHom`,
  `AlgebraicGeometry.Scheme.isLocallySurjective_fppfOver_powHom`,
  `AlgebraicGeometry.Scheme.isLocallySurjective_syntomicGmPowHom`,
  `AlgebraicGeometry.Scheme.isLocallySurjective_fppfGmPowHom`: radical unit in
  `AdjoinRoot (X ^ n - C u)` and unconditional syntomic/fppf local surjectivity of $(-)^n$.
- `AlgebraicGeometry.Scheme.isLocallySurjective_smallEtalePowHom`,
  `AlgebraicGeometry.Scheme.epi_smallEtalePowHom`,
  `AlgebraicGeometry.Scheme.smallEtaleKummerShortComplex`,
  `AlgebraicGeometry.Scheme.shortExact_smallEtaleKummerShortComplex`,
  `AlgebraicGeometry.Scheme.injective_H0_map_smallEtaleMuToGm`,
  `AlgebraicGeometry.Scheme.exact_H0_smallEtaleKummer`,
  `AlgebraicGeometry.Scheme.kummerLongExactSequence`,
  `AlgebraicGeometry.Scheme.exact_kummerLongExactSequence`, `AlgebraicGeometry.Scheme.kummerDelta`,
  `AlgebraicGeometry.Scheme.kummerDelta_eq_zero_iff`,
  `AlgebraicGeometry.Scheme.mem_ker_kummerDelta_iff`: Kummer short exact sequence and cohomology.
- `AlgebraicGeometry.Scheme.isUnit_two_spec_rat`,
  `AlgebraicGeometry.Scheme.kummerDelta_neg_one_spec_rat_ne_zero`,
  `AlgebraicGeometry.Scheme.nontrivial_H1_smallEtaleMu_two_spec_rat`,
  `AlgebraicGeometry.Scheme.not_isUnit_two_spec_ratFunc_zmod2`,
  `AlgebraicGeometry.Scheme.not_isLocallySurjective_smallEtalePowHom_two_ratFunc_zmod2`,
  `AlgebraicGeometry.Scheme.not_epi_smallEtalePowHom_two_ratFunc_zmod2`,
  `AlgebraicGeometry.Scheme.not_shortExact_smallEtaleKummerShortComplex_two_ratFunc_zmod2`:
  non-vacuity over $\mathrm{Spec}(\mathbb{Q})$ and sharpness over $\mathrm{Spec}(\mathbb{F}_2(t))$.
-/

public noncomputable section

open CategoryTheory Limits Opposite Polynomial AlgebraicGeometry

universe u

/-! ### 1. Radical Quotients `A[X] / (X^n - u)` and Standard Syntomic / Étale Properties -/

namespace Polynomial

section AdjoinRootPowSubUnit

variable {A : Type u} [CommRing A] {n : ℕ}

/-- For `1 ≤ n` and any unit `u : Aˣ`, the canonical root of `X ^ n - C (u : A)` in
`AdjoinRoot (X ^ n - C (u : A))` is a unit with inverse
`algebraMap A _ ↑u⁻¹ * AdjoinRoot.root _ ^ (n - 1)` and `n`-th power `algebraMap A _ u`. -/
@[expose] def adjoinRootPowSubUnit (hn : 1 ≤ n) (u : Aˣ) :
    (AdjoinRoot (X ^ n - C (u : A)))ˣ :=
  Units.mkOfMulEqOne (AdjoinRoot.root (X ^ n - C (u : A)))
    (algebraMap A _ (↑u⁻¹ : A) * AdjoinRoot.root (X ^ n - C (u : A)) ^ (n - 1)) <| by
      have hpow : AdjoinRoot.root (X ^ n - C (u : A)) ^ n =
          algebraMap A (AdjoinRoot (X ^ n - C (u : A))) (u : A) := by
        have h0 : AdjoinRoot.mk (X ^ n - C (u : A)) (X ^ n - C (u : A)) = 0 := AdjoinRoot.mk_self
        rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
      calc AdjoinRoot.root _ * (algebraMap A _ (↑u⁻¹ : A) * AdjoinRoot.root _ ^ (n - 1))
        _ = algebraMap A _ (↑u⁻¹ : A) * (AdjoinRoot.root _ * AdjoinRoot.root _ ^ (n - 1)) := by
            ring
        _ = algebraMap A _ (↑u⁻¹ : A) * AdjoinRoot.root _ ^ n := by
            rw [← pow_succ', Nat.sub_add_cancel hn]
        _ = algebraMap A _ ((↑u⁻¹ : A) * (u : A)) := by rw [hpow, map_mul]
        _ = 1 := by rw [Units.inv_mul, map_one]

/-- Unfolding lemma identifying the underlying value of `adjoinRootPowSubUnit hn u`. -/
theorem adjoinRootPowSubUnit_def (hn : 1 ≤ n) (u : Aˣ) :
    (adjoinRootPowSubUnit hn u : AdjoinRoot (X ^ n - C (u : A))) =
      AdjoinRoot.root (X ^ n - C (u : A)) := rfl

/-- The underlying ring element of `adjoinRootPowSubUnit hn u` is `AdjoinRoot.root`. -/
@[simp, grind =] lemma val_adjoinRootPowSubUnit (hn : 1 ≤ n) (u : Aˣ) :
    (adjoinRootPowSubUnit hn u : AdjoinRoot (X ^ n - C (u : A))) =
      AdjoinRoot.root (X ^ n - C (u : A)) := rfl

/-- Explicit formula for the inverse of `adjoinRootPowSubUnit hn u` in `AdjoinRoot`. -/
@[simp, grind =] lemma val_inv_adjoinRootPowSubUnit (hn : 1 ≤ n) (u : Aˣ) :
    (↑(adjoinRootPowSubUnit hn u)⁻¹ : AdjoinRoot (X ^ n - C (u : A))) =
      algebraMap A _ (↑u⁻¹ : A) * AdjoinRoot.root (X ^ n - C (u : A)) ^ (n - 1) := rfl

/-- Raising `adjoinRootPowSubUnit hn u` to the `n`-th power recovers the image of `u`. -/
@[simp, grind =] lemma adjoinRootPowSubUnit_pow (hn : 1 ≤ n) (u : Aˣ) :
    adjoinRootPowSubUnit hn u ^ n =
      Units.map (algebraMap A (AdjoinRoot (X ^ n - C (u : A)))).toMonoidHom u := by
  ext
  simp only [Units.val_pow_eq_pow_val, val_adjoinRootPowSubUnit, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  have h0 : AdjoinRoot.mk (X ^ n - C (u : A)) (X ^ n - C (u : A)) = 0 := AdjoinRoot.mk_self
  rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0

/-- For `1 ≤ n` and any unit `u : Aˣ`, `AdjoinRoot (X ^ n - C (u : A))` is standard syntomic of
relative dimension `0` over `A`. -/
theorem isStandardSyntomicOfRelativeDimension_adjoinRoot_X_pow_sub_C (hn : 1 ≤ n) (u : Aˣ) :
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 0 A (AdjoinRoot (X ^ n - C (u : A))) :=
  (monic_X_pow_sub_C (u : A) (by omega)).isStandardSyntomicOfRelativeDimension_adjoinRoot

/-- For `1 ≤ n` and any unit `u : Aˣ`, `AdjoinRoot (X ^ n - C (u : A))` is a free `A`-module. -/
theorem free_adjoinRoot_X_pow_sub_C (hn : 1 ≤ n) (u : Aˣ) :
    Module.Free A (AdjoinRoot (X ^ n - C (u : A))) :=
  Module.Free.of_basis (AdjoinRoot.powerBasis' (monic_X_pow_sub_C (u : A) (by omega))).basis

/-- For `1 ≤ n` and any unit `u : Aˣ`, `AdjoinRoot (X ^ n - C (u : A))` is faithfully flat over
`A`. -/
theorem faithfullyFlat_adjoinRoot_X_pow_sub_C (hn : 1 ≤ n) (u : Aˣ) :
    Module.FaithfullyFlat A (AdjoinRoot (X ^ n - C (u : A))) := by
  cases subsingleton_or_nontrivial A
  · have := free_adjoinRoot_X_pow_sub_C hn u
    exact ⟨fun m hm ↦ False.elim (hm.ne_top (Subsingleton.elim m ⊤))⟩
  · exact (monic_X_pow_sub_C (u : A) (by omega)).faithfullyFlat_adjoinRoot
      (by rw [natDegree_X_pow_sub_C]; omega)

/-- For `1 ≤ n` and any unit `u : Aˣ`, `Spec (AdjoinRoot (X ^ n - C (u : A))) ⟶ Spec A` is
surjective. -/
theorem surjective_specMap_adjoinRoot_X_pow_sub_C (hn : 1 ≤ n) (u : Aˣ) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap A (AdjoinRoot (X ^ n - C (u : A)))))) := by
  have := faithfullyFlat_adjoinRoot_X_pow_sub_C hn u
  exact ((flat_and_surjective_SpecMap_iff _).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).2

/-- For `1 ≤ n`, `IsUnit (n : A)`, and any unit `u : Aˣ`, `AdjoinRoot (X ^ n - C (u : A))` is a
standard étale `A`-algebra. -/
theorem isStandardEtale_adjoinRoot_X_pow_sub_C (hn : 1 ≤ n) (hunit : IsUnit (n : A)) (u : Aˣ) :
    Algebra.IsStandardEtale A (AdjoinRoot (X ^ n - C (u : A))) := by
  have hmonic : (X ^ n - C (u : A)).Monic := monic_X_pow_sub_C (u : A) (by omega)
  refine hmonic.isStandardEtale_adjoinRoot (separable_iff_isUnit_mk_derivative.mpr ?_)
  rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, map_pow,
    AdjoinRoot.mk_X, AdjoinRoot.mk_C]
  exact (hunit.map (AdjoinRoot.of _)).mul ((adjoinRootPowSubUnit hn u).isUnit.pow (n - 1))

end AdjoinRootPowSubUnit

end Polynomial

/-! ### 2. Small Structure Sheaves, Group Sheaves `𝔾_a`, `𝔾_m`, and Roots of Unity `μ_n` -/

namespace AlgebraicGeometry.Scheme

private lemma over_monotone (S : Scheme.{u}) {J K : GrothendieckTopology Scheme.{u}}
    (hle : J ≤ K) : J.over S ≤ K.over S :=
  fun Y _ hR ↦ hle Y.left hR

private lemma isContinuous_of_le {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {J₁ J₂ : GrothendieckTopology C} {K₁ K₂ : GrothendieckTopology D}
    (hJ : J₁ ≤ J₂) (hK : K₁ ≤ K₂) [F.IsContinuous J₂ K₁] :
    F.IsContinuous J₁ K₂ where
  op_comp_isSheaf_of_types G :=
    fun _ R hR ↦ F.op_comp_isSheaf_of_types J₂ K₁ ⟨G.obj, G.property.of_le hK⟩ R (hJ _ hR)

/-- The forgetful functor `Etale.forget S : S.Etale ⥤ Over S` is continuous from the small étale
topology `S.smallEtaleTopology` to the big fpqc topology `fpqcTopology.over S`. -/
instance instIsContinuousForgetSmallEtaleFpqcOver (S : Scheme.{u}) :
    (Etale.forget S).IsContinuous S.smallEtaleTopology (fpqcTopology.over S) :=
  isContinuous_of_le (Etale.forget S) le_rfl
    (over_monotone S (etaleTopology_le_fppfTopology.trans fppfTopology_le_fpqcTopology))

/-- The forgetful functor `Etale.forget S : S.Etale ⥤ Over S` is continuous from the small
Nisnevich topology `S.smallNisnevichTopology` to the big fpqc topology `fpqcTopology.over S`. -/
instance instIsContinuousForgetSmallNisnevichFpqcOver (S : Scheme.{u}) :
    (Etale.forget S).IsContinuous S.smallNisnevichTopology (fpqcTopology.over S) :=
  isContinuous_of_le (Etale.forget S) S.smallNisnevichTopology_le_smallEtaleTopology le_rfl

/-- The category `S.Etale` of schemes étale over `S` has a terminal object, witnessed by
`Etale.mk (𝟙 S)`. -/
instance instHasTerminalSmallEtale (S : Scheme.{u}) : HasTerminal S.Etale :=
  (Etale.mkIdTerminal S).hasTerminal

section SmallSheaves

variable (S : Scheme.{u})

/-- The structure sheaf `𝒪_{S_ét}` of commutative rings on the small étale site of `S`, obtained by
restricting `S.bigStructureSheaf` along `Etale.forget S`. -/
@[expose] def smallEtaleStructureSheaf : Sheaf S.smallEtaleTopology CommRingCat.{u} :=
  ((Etale.forget S).sheafPushforwardContinuous CommRingCat.{u}
    S.smallEtaleTopology (fpqcTopology.over S)).obj S.bigStructureSheaf

/-- Definitional equation for `smallEtaleStructureSheaf`. -/
theorem smallEtaleStructureSheaf_def : S.smallEtaleStructureSheaf =
    ((Etale.forget S).sheafPushforwardContinuous CommRingCat.{u}
      S.smallEtaleTopology (fpqcTopology.over S)).obj S.bigStructureSheaf := rfl

/-- Sections of `S.smallEtaleStructureSheaf` over `U : S.Etale` are `Γ(U.left, ⊤)`. -/
@[simp, grind =] lemma smallEtaleStructureSheaf_obj (U : S.Etale) :
    S.smallEtaleStructureSheaf.obj.obj (op U) = Γ(U.left, ⊤) := rfl

/-- Restriction of `S.smallEtaleStructureSheaf` along `f : U ⟶ V` is `f.left.appTop`. -/
@[simp, grind =] lemma smallEtaleStructureSheaf_map {U V : S.Etale} (f : U ⟶ V) :
    S.smallEtaleStructureSheaf.obj.map f.op = f.left.appTop := rfl

/-- The structure sheaf `𝒪_{S_Nis}` of commutative rings on the small Nisnevich site of `S`,
obtained by restricting `S.bigStructureSheaf` along `Etale.forget S`. -/
@[expose] def smallNisnevichStructureSheaf : Sheaf S.smallNisnevichTopology CommRingCat.{u} :=
  ((Etale.forget S).sheafPushforwardContinuous CommRingCat.{u}
    S.smallNisnevichTopology (fpqcTopology.over S)).obj S.bigStructureSheaf

/-- Definitional equation for `smallNisnevichStructureSheaf`. -/
theorem smallNisnevichStructureSheaf_def : S.smallNisnevichStructureSheaf =
    ((Etale.forget S).sheafPushforwardContinuous CommRingCat.{u}
      S.smallNisnevichTopology (fpqcTopology.over S)).obj S.bigStructureSheaf := rfl

/-- Sections of `S.smallNisnevichStructureSheaf` over `U : S.Etale` are `Γ(U.left, ⊤)`. -/
@[simp, grind =] lemma smallNisnevichStructureSheaf_obj (U : S.Etale) :
    S.smallNisnevichStructureSheaf.obj.obj (op U) = Γ(U.left, ⊤) := rfl

/-- Restriction of `S.smallNisnevichStructureSheaf` along `f : U ⟶ V` is `f.left.appTop`. -/
@[simp, grind =] lemma smallNisnevichStructureSheaf_map {U V : S.Etale} (f : U ⟶ V) :
    S.smallNisnevichStructureSheaf.obj.map f.op = f.left.appTop := rfl

/-- The additive group sheaf `𝔾_a : U ↦ Γ(U, 𝒪_U)` on the small étale site of `S`. -/
@[expose] def smallEtaleGa : Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology (fpqcTopology.over S)).obj S.Ga

/-- Definitional equation for `smallEtaleGa`. -/
theorem smallEtaleGa_def : S.smallEtaleGa =
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology (fpqcTopology.over S)).obj S.Ga := rfl

/-- Sections of `S.smallEtaleGa` over `U : S.Etale` are `AddCommGrpCat.of Γ(U.left, ⊤)`. -/
@[grind =] lemma smallEtaleGa_obj (U : S.Etale) :
    S.smallEtaleGa.obj.obj (op U) = AddCommGrpCat.of Γ(U.left, ⊤) := rfl

/-- Restriction of `S.smallEtaleGa` along `f : U ⟶ V` applies `f.left.appTop`. -/
@[simp, grind =] lemma smallEtaleGa_map_apply {U V : S.Etale} (f : U ⟶ V) (a : Γ(V.left, ⊤)) :
    S.smallEtaleGa.obj.map f.op a = f.left.appTop a := rfl

/-- The additive group sheaf `𝔾_a : U ↦ Γ(U, 𝒪_U)` on the small Nisnevich site of `S`. -/
@[expose] def smallNisnevichGa : Sheaf S.smallNisnevichTopology AddCommGrpCat.{u} :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallNisnevichTopology (fpqcTopology.over S)).obj S.Ga

/-- Definitional equation for `smallNisnevichGa`. -/
theorem smallNisnevichGa_def : S.smallNisnevichGa =
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallNisnevichTopology (fpqcTopology.over S)).obj S.Ga := rfl

/-- Sections of `S.smallNisnevichGa` over `U : S.Etale` are `AddCommGrpCat.of Γ(U.left, ⊤)`. -/
@[grind =] lemma smallNisnevichGa_obj (U : S.Etale) :
    S.smallNisnevichGa.obj.obj (op U) = AddCommGrpCat.of Γ(U.left, ⊤) := rfl

/-- Restriction of `S.smallNisnevichGa` along `f : U ⟶ V` applies `f.left.appTop`. -/
@[simp, grind =] lemma smallNisnevichGa_map_apply {U V : S.Etale} (f : U ⟶ V) (a : Γ(V.left, ⊤)) :
    S.smallNisnevichGa.obj.map f.op a = f.left.appTop a := rfl

/-- The multiplicative group sheaf `𝔾_m : U ↦ Additive Γ(U, 𝒪_U)ˣ` on `S_ét`. -/
@[expose] def smallEtaleGm : Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology (fpqcTopology.over S)).obj S.Gm

/-- Definitional equation for `smallEtaleGm`. -/
theorem smallEtaleGm_def : S.smallEtaleGm =
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology (fpqcTopology.over S)).obj S.Gm := rfl

/-- Sections of `S.smallEtaleGm` over `U` are `AddCommGrpCat.of (Additive Γ(U.left, ⊤)ˣ)`. -/
@[grind =] lemma smallEtaleGm_obj (U : S.Etale) :
    S.smallEtaleGm.obj.obj (op U) = AddCommGrpCat.of (Additive Γ(U.left, ⊤)ˣ) := rfl

/-- Restriction of `S.smallEtaleGm` along `f : U ⟶ V` maps units via `f.left.appTop`. -/
@[simp, grind =] lemma smallEtaleGm_map_apply {U V : S.Etale} (f : U ⟶ V)
    (u : Additive Γ(V.left, ⊤)ˣ) :
    S.smallEtaleGm.obj.map f.op u =
      Additive.ofMul (Units.map f.left.appTop.hom.toMonoidHom u.toMul) := rfl

/-- The multiplicative group sheaf `𝔾_m : U ↦ Additive Γ(U, 𝒪_U)ˣ` on `S_Nis`. -/
@[expose] def smallNisnevichGm : Sheaf S.smallNisnevichTopology AddCommGrpCat.{u} :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallNisnevichTopology (fpqcTopology.over S)).obj S.Gm

/-- Definitional equation for `smallNisnevichGm`. -/
theorem smallNisnevichGm_def : S.smallNisnevichGm =
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallNisnevichTopology (fpqcTopology.over S)).obj S.Gm := rfl

/-- Sections of `S.smallNisnevichGm` over `U` are `AddCommGrpCat.of (Additive Γ(U.left, ⊤)ˣ)`. -/
@[grind =] lemma smallNisnevichGm_obj (U : S.Etale) :
    S.smallNisnevichGm.obj.obj (op U) = AddCommGrpCat.of (Additive Γ(U.left, ⊤)ˣ) := rfl

/-- Restriction of `S.smallNisnevichGm` along `f : U ⟶ V` maps units via `f.left.appTop`. -/
@[simp, grind =] lemma smallNisnevichGm_map_apply {U V : S.Etale} (f : U ⟶ V)
    (u : Additive Γ(V.left, ⊤)ˣ) :
    S.smallNisnevichGm.obj.map f.op u =
      Additive.ofMul (Units.map f.left.appTop.hom.toMonoidHom u.toMul) := rfl

/-- The `n`-th power endomorphism `(-)^n : 𝔾_m ⟶ 𝔾_m` on the small étale site of `S`. -/
@[expose] def smallEtalePowHom (n : ℕ) : S.smallEtaleGm ⟶ S.smallEtaleGm :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology (fpqcTopology.over S)).map (S.powHom n)

/-- Definitional equation for `smallEtalePowHom`. -/
theorem smallEtalePowHom_def (n : ℕ) : S.smallEtalePowHom n =
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology (fpqcTopology.over S)).map (S.powHom n) := rfl

/-- On sections over `U`, `S.smallEtalePowHom n` raises units to the `n`-th power. -/
@[simp, grind =]
lemma smallEtalePowHom_app_apply (n : ℕ) (U : S.Etale) (u : Additive Γ(U.left, ⊤)ˣ) :
    (S.smallEtalePowHom n).hom.app (op U) u = Additive.ofMul (u.toMul ^ n) :=
  S.powHom_app_apply n ((Etale.forget S).obj U) u

/-- The `n`-th power endomorphism `(-)^n : 𝔾_m ⟶ 𝔾_m` on the small Nisnevich site of `S`. -/
@[expose] def smallNisnevichPowHom (n : ℕ) : S.smallNisnevichGm ⟶ S.smallNisnevichGm :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallNisnevichTopology (fpqcTopology.over S)).map (S.powHom n)

/-- Definitional equation for `smallNisnevichPowHom`. -/
theorem smallNisnevichPowHom_def (n : ℕ) : S.smallNisnevichPowHom n =
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallNisnevichTopology (fpqcTopology.over S)).map (S.powHom n) := rfl

/-- On sections over `U`, `S.smallNisnevichPowHom n` raises units to the `n`-th power. -/
@[simp, grind =]
lemma smallNisnevichPowHom_app_apply (n : ℕ) (U : S.Etale) (u : Additive Γ(U.left, ⊤)ˣ) :
    (S.smallNisnevichPowHom n).hom.app (op U) u = Additive.ofMul (u.toMul ^ n) :=
  S.powHom_app_apply n ((Etale.forget S).obj U) u

/-- The sheaf `μ_n` of `n`-th roots of unity on the small étale site of `S`. -/
@[expose] def smallEtaleMu (n : ℕ) : Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology (fpqcTopology.over S)).obj (S.mu n)

/-- Definitional equation for `smallEtaleMu`. -/
theorem smallEtaleMu_def (n : ℕ) : S.smallEtaleMu n =
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology (fpqcTopology.over S)).obj (S.mu n) := rfl

/-- Sections of `S.smallEtaleMu n` over `U` are `Additive (rootsOfUnity n Γ(U.left, ⊤))`. -/
@[grind =] lemma smallEtaleMu_obj (n : ℕ) (U : S.Etale) :
    (S.smallEtaleMu n).obj.obj (op U) =
      AddCommGrpCat.of (Additive (rootsOfUnity n Γ(U.left, ⊤))) := rfl

/-- Restriction of `S.smallEtaleMu n` along `f : U ⟶ V` restricts roots of unity. -/
@[simp, grind =] lemma smallEtaleMu_map_apply (n : ℕ) {U V : S.Etale} (f : U ⟶ V)
    (u : Additive (rootsOfUnity n Γ(V.left, ⊤))) :
    (S.smallEtaleMu n).obj.map f.op u =
      Additive.ofMul (restrictRootsOfUnity f.left.appTop.hom n u.toMul) := rfl

/-- The sheaf `μ_n` of `n`-th roots of unity on the small Nisnevich site of `S`. -/
@[expose] def smallNisnevichMu (n : ℕ) : Sheaf S.smallNisnevichTopology AddCommGrpCat.{u} :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallNisnevichTopology (fpqcTopology.over S)).obj (S.mu n)

/-- Definitional equation for `smallNisnevichMu`. -/
theorem smallNisnevichMu_def (n : ℕ) : S.smallNisnevichMu n =
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallNisnevichTopology (fpqcTopology.over S)).obj (S.mu n) := rfl

/-- Sections of `S.smallNisnevichMu n` over `U` are `Additive (rootsOfUnity n Γ(U.left, ⊤))`. -/
@[grind =] lemma smallNisnevichMu_obj (n : ℕ) (U : S.Etale) :
    (S.smallNisnevichMu n).obj.obj (op U) =
      AddCommGrpCat.of (Additive (rootsOfUnity n Γ(U.left, ⊤))) := rfl

/-- Restriction of `S.smallNisnevichMu n` along `f : U ⟶ V` restricts roots of unity. -/
@[simp, grind =] lemma smallNisnevichMu_map_apply (n : ℕ) {U V : S.Etale} (f : U ⟶ V)
    (u : Additive (rootsOfUnity n Γ(V.left, ⊤))) :
    (S.smallNisnevichMu n).obj.map f.op u =
      Additive.ofMul (restrictRootsOfUnity f.left.appTop.hom n u.toMul) := rfl

/-- The canonical inclusion `ι_n : μ_n ⟶ 𝔾_m` on the small étale site of `S`. -/
@[expose] def smallEtaleMuToGm (n : ℕ) : S.smallEtaleMu n ⟶ S.smallEtaleGm :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology (fpqcTopology.over S)).map (S.muToGm n)

/-- Definitional equation for `smallEtaleMuToGm`. -/
theorem smallEtaleMuToGm_def (n : ℕ) : S.smallEtaleMuToGm n =
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology (fpqcTopology.over S)).map (S.muToGm n) := rfl

/-- On sections over `U`, `S.smallEtaleMuToGm n` is the inclusion of `n`-th roots of unity. -/
@[simp, grind =] lemma smallEtaleMuToGm_app_apply (n : ℕ) (U : S.Etale)
    (u : Additive (rootsOfUnity n Γ(U.left, ⊤))) :
    (S.smallEtaleMuToGm n).hom.app (op U) u = Additive.ofMul (u.toMul : Γ(U.left, ⊤)ˣ) :=
  S.muToGm_app_apply n ((Etale.forget S).obj U) u

/-- On `S_ét`, composing `μ_n ⟶ 𝔾_m` with the `n`-th power map `𝔾_m ⟶ 𝔾_m` is zero. -/
@[reassoc (attr := simp), grind =] lemma smallEtaleMuToGm_comp_powHom (n : ℕ) :
    S.smallEtaleMuToGm n ≫ S.smallEtalePowHom n = 0 := by
  let F := (Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology (fpqcTopology.over S)
  exact (F.map_comp (S.muToGm n) (S.powHom n)).symm.trans
    ((congrArg F.map (S.muToGm_comp_powHom n)).trans (F.map_zero _ _))

/-- The canonical inclusion `ι_n : μ_n ⟶ 𝔾_m` on the small Nisnevich site of `S`. -/
@[expose] def smallNisnevichMuToGm (n : ℕ) : S.smallNisnevichMu n ⟶ S.smallNisnevichGm :=
  ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallNisnevichTopology (fpqcTopology.over S)).map (S.muToGm n)

/-- Definitional equation for `smallNisnevichMuToGm`. -/
theorem smallNisnevichMuToGm_def (n : ℕ) : S.smallNisnevichMuToGm n =
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallNisnevichTopology (fpqcTopology.over S)).map (S.muToGm n) := rfl

/-- On sections over `U`, `S.smallNisnevichMuToGm n` is the inclusion of `n`-th roots of unity. -/
@[simp, grind =] lemma smallNisnevichMuToGm_app_apply (n : ℕ) (U : S.Etale)
    (u : Additive (rootsOfUnity n Γ(U.left, ⊤))) :
    (S.smallNisnevichMuToGm n).hom.app (op U) u = Additive.ofMul (u.toMul : Γ(U.left, ⊤)ˣ) :=
  S.muToGm_app_apply n ((Etale.forget S).obj U) u

/-- On `S_Nis`, composing `μ_n ⟶ 𝔾_m` with the `n`-th power map `𝔾_m ⟶ 𝔾_m` is zero. -/
@[reassoc (attr := simp), grind =] lemma smallNisnevichMuToGm_comp_powHom (n : ℕ) :
    S.smallNisnevichMuToGm n ≫ S.smallNisnevichPowHom n = 0 := by
  let F := (Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
    S.smallNisnevichTopology (fpqcTopology.over S)
  exact (F.map_comp (S.muToGm n) (S.powHom n)).symm.trans
    ((congrArg F.map (S.muToGm_comp_powHom n)).trans (F.map_zero _ _))

/-! ### 3. Global Sections, Kernel Exactness of `μ_n`, and Syntomic/fppf Local Surjectivity -/

/-- Global sections of the small étale structure sheaf `𝒪_{S_ét}` canonically identify with
`Γ(S, ⊤)`. -/
@[expose] def smallEtaleStructureSheafGammaIso :
    (Sheaf.Γ S.smallEtaleTopology CommRingCat.{u}).obj S.smallEtaleStructureSheaf ≅ Γ(S, ⊤) :=
  (Sheaf.ΓNatIsoSheafSections S.smallEtaleTopology CommRingCat.{u}
    (Etale.mkIdTerminal S)).app S.smallEtaleStructureSheaf

/-- Global sections of the small Nisnevich structure sheaf `𝒪_{S_Nis}` canonically identify with
`Γ(S, ⊤)`. -/
@[expose] def smallNisnevichStructureSheafGammaIso :
    (Sheaf.Γ S.smallNisnevichTopology CommRingCat.{u}).obj S.smallNisnevichStructureSheaf ≅
      Γ(S, ⊤) :=
  (Sheaf.ΓNatIsoSheafSections S.smallNisnevichTopology CommRingCat.{u}
    (Etale.mkIdTerminal S)).app S.smallNisnevichStructureSheaf

/-- Degree-`0` étale cohomology `H^0(S_ét, 𝔾_m)` canonically identifies with `Additive Γ(S, ⊤)ˣ`. -/
@[expose] def smallEtaleGmH0AddEquiv : S.smallEtaleGm.H 0 ≃+ Additive Γ(S, ⊤)ˣ :=
  Sheaf.H.equiv₀ S.smallEtaleGm (Etale.mkIdTerminal S)

/-- Definitional equation for `smallEtaleGmH0AddEquiv`. -/
theorem smallEtaleGmH0AddEquiv_def :
    S.smallEtaleGmH0AddEquiv = Sheaf.H.equiv₀ S.smallEtaleGm (Etale.mkIdTerminal S) := rfl

/-- Degree-`0` étale cohomology `H^0(S_ét, μ_n)` canonically identifies with
`Additive (rootsOfUnity n Γ(S, ⊤))`. -/
@[expose] def smallEtaleMuH0AddEquiv (n : ℕ) :
    (S.smallEtaleMu n).H 0 ≃+ Additive (rootsOfUnity n Γ(S, ⊤)) :=
  Sheaf.H.equiv₀ (S.smallEtaleMu n) (Etale.mkIdTerminal S)

/-- Definitional equation for `smallEtaleMuH0AddEquiv`. -/
theorem smallEtaleMuH0AddEquiv_def (n : ℕ) :
    S.smallEtaleMuH0AddEquiv n = Sheaf.H.equiv₀ (S.smallEtaleMu n) (Etale.mkIdTerminal S) := rfl

/-- On the small étale site `S_ét`, `smallEtaleMuToGm S n` exhibits `μ_n` as the categorical kernel
of `(-)^n : 𝔾_m ⟶ 𝔾_m` for every `n : ℕ`. -/
@[expose] def isLimitSmallEtaleMuKernelFork (n : ℕ) :
    IsLimit (KernelFork.ofι (S.smallEtaleMuToGm n) (S.smallEtaleMuToGm_comp_powHom n)) :=
  isLimitForkMapOfIsLimit'
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology (fpqcTopology.over S))
    (S.muToGm_comp_powHom n) (S.isLimitMuKernelFork n)

/-- On the small Nisnevich site `S_Nis`, `smallNisnevichMuToGm S n` exhibits `μ_n` as the
categorical kernel of `(-)^n : 𝔾_m ⟶ 𝔾_m` for every `n : ℕ`. -/
@[expose] def isLimitSmallNisnevichMuKernelFork (n : ℕ) :
    IsLimit (KernelFork.ofι (S.smallNisnevichMuToGm n) (S.smallNisnevichMuToGm_comp_powHom n)) :=
  isLimitForkMapOfIsLimit'
    ((Etale.forget S).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallNisnevichTopology (fpqcTopology.over S))
    (S.muToGm_comp_powHom n) (S.isLimitMuKernelFork n)

/-- The canonical inclusion `μ_n ⟶ 𝔾_m` on `S_ét` is a monomorphism for every `n : ℕ`. -/
instance instMonoSmallEtaleMuToGm (n : ℕ) : Mono (S.smallEtaleMuToGm n) :=
  Fork.IsLimit.mono (S.isLimitSmallEtaleMuKernelFork n)

/-- The canonical inclusion `μ_n ⟶ 𝔾_m` on `S_Nis` is a monomorphism for every `n : ℕ`. -/
instance instMonoSmallNisnevichMuToGm (n : ℕ) : Mono (S.smallNisnevichMuToGm n) :=
  Fork.IsLimit.mono (S.isLimitSmallNisnevichMuKernelFork n)

/-- The multiplicative group sheaf `𝔾_m` on `(Over S, syntomicTopology.over S)`. -/
@[expose] def syntomicGm : Sheaf (syntomicTopology.over S) AddCommGrpCat.{u} where
  obj := S.Gm.obj
  property := S.Gm.property.of_le fun Y _ hR ↦
    (syntomicTopology_le_fppfTopology.trans fppfTopology_le_fpqcTopology) Y.left hR

/-- The `n`-th power endomorphism `(-)^n : 𝔾_m ⟶ 𝔾_m` on `(Over S, syntomicTopology.over S)`. -/
@[expose] def syntomicGmPowHom (n : ℕ) : S.syntomicGm ⟶ S.syntomicGm where
  hom := (S.powHom n).hom

/-- The underlying presheaf morphism of `S.syntomicGmPowHom n` is `(S.powHom n).hom`. -/
@[simp, grind =]
lemma syntomicGmPowHom_hom (n : ℕ) : (S.syntomicGmPowHom n).hom = (S.powHom n).hom := rfl

/-- The multiplicative group sheaf `𝔾_m` on the big fppf site `(Over S, fppfTopology.over S)`. -/
@[expose] def fppfGm : Sheaf (fppfTopology.over S) AddCommGrpCat.{u} where
  obj := S.Gm.obj
  property := S.Gm.property.of_le fun Y _ hR ↦ fppfTopology_le_fpqcTopology Y.left hR

/-- The `n`-th power endomorphism `(-)^n : 𝔾_m ⟶ 𝔾_m` on `(Over S, fppfTopology.over S)`. -/
@[expose] def fppfGmPowHom (n : ℕ) : S.fppfGm ⟶ S.fppfGm where
  hom := (S.powHom n).hom

/-- The underlying presheaf morphism of `S.fppfGmPowHom n` is `(S.powHom n).hom`. -/
@[simp, grind =] lemma fppfGmPowHom_hom (n : ℕ) : (S.fppfGmPowHom n).hom = (S.powHom n).hom := rfl

end SmallSheaves

private lemma lift_unit_spec_adjoinRoot {T : Scheme.{u}} {A : CommRingCat.{u}}
    (g₀ : Spec A ⟶ T) {n : ℕ} (hn : 1 ≤ n) (u : Γ(T, ⊤)ˣ) (u_A : Aˣ)
    (hu_A : u_A = Units.map (g₀.appTop ≫ (Scheme.ΓSpecIso A).hom).hom.toMonoidHom u) :
    ∃ v : Γ(Spec (.of (AdjoinRoot (X ^ n - C (u_A : A)))), ⊤)ˣ,
      v ^ n = Units.map
        (Spec.map (CommRingCat.ofHom (algebraMap A (AdjoinRoot (X ^ n - C (u_A : A))))) ≫
          g₀).appTop.hom.toMonoidHom u := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap A (AdjoinRoot (X ^ n - C (u_A : A)))))
  refine ⟨Units.map (Scheme.ΓSpecIso (.of (AdjoinRoot (X ^ n - C (u_A : A))))).inv.hom.toMonoidHom
    (adjoinRootPowSubUnit hn u_A), ?_⟩
  rw [← map_pow, adjoinRootPowSubUnit_pow]
  ext
  have hnat := congr($(Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap A (AdjoinRoot (X ^ n - C (u_A : A)))))) (u_A : A))
  have huA : (Scheme.ΓSpecIso A).inv (u_A : A) = g₀.appTop u.val := by
    rw [hu_A]
    change (Scheme.ΓSpecIso A).inv ((g₀.appTop ≫ (Scheme.ΓSpecIso A).hom) u.val) = g₀.appTop u.val
    rw [ConcreteCategory.comp_apply, Iso.hom_inv_id_apply]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at hnat ⊢
  exact hnat.trans (congrArg p.appTop huA)

private lemma exists_syntomic_arrows_pow_eq (T : Scheme.{u}) {n : ℕ} (hn : 1 ≤ n)
    (u : Γ(T, ⊤)ˣ) :
    ∃ (ι : Type u) (Z : ι → Scheme.{u}) (g : ∀ i, Z i ⟶ T),
      (∀ x, ∃ i, x ∈ Set.range (g i)) ∧
      (∀ i, Syntomic (g i)) ∧
      (∀ i, ∃ v : Γ(Z i, ⊤)ˣ, v ^ n = Units.map (g i).appTop.hom.toMonoidHom u) := by
  let 𝒰 := T.affineOpenCover
  let u_i : ∀ i : 𝒰.I₀, (𝒰.X i)ˣ := fun i ↦
    Units.map ((𝒰.f i).appTop ≫ (Scheme.ΓSpecIso (𝒰.X i)).hom).hom.toMonoidHom u
  let p_i : ∀ i : 𝒰.I₀,
      Spec (.of (AdjoinRoot (X ^ n - C (u_i i : 𝒰.X i)))) ⟶ Spec (𝒰.X i) := fun i ↦
    Spec.map (CommRingCat.ofHom (algebraMap (𝒰.X i) (AdjoinRoot (X ^ n - C (u_i i : 𝒰.X i)))))
  refine ⟨𝒰.I₀, fun i ↦ Spec (.of (AdjoinRoot (X ^ n - C (u_i i : 𝒰.X i)))),
    fun i ↦ p_i i ≫ 𝒰.f i, ?_, ?_, fun i ↦ lift_unit_spec_adjoinRoot (𝒰.f i) hn u (u_i i) rfl⟩
  · intro x; obtain ⟨i, y, rfl⟩ := 𝒰.openCover.exists_eq x
    obtain ⟨z, rfl⟩ := (surjective_specMap_adjoinRoot_X_pow_sub_C hn (u_i i)).1 y
    exact ⟨i, z, rfl⟩
  · intro i
    have hstd := isStandardSyntomicOfRelativeDimension_adjoinRoot_X_pow_sub_C hn (u_i i)
    have hp : Syntomic (p_i i) :=
      (syntomic_SpecMap_iff _).mpr (RingHom.isSyntomic_algebraMap.mpr inferInstance)
    exact inferInstance

/-- For `1 ≤ n`, the `n`-th power presheaf morphism `(S.powHom n).hom` on `𝔾_m` is unconditionally
locally surjective on the big syntomic site `(Over S, syntomicTopology.over S)`. -/
theorem isLocallySurjective_syntomicOver_powHom (S : Scheme.{u}) {n : ℕ} (hn : 1 ≤ n) :
    Presheaf.IsLocallySurjective (syntomicTopology.over S) (S.powHom n).hom where
  imageSieve_mem {T} u := by
    obtain ⟨ι, Z, g, hsurj, hsyn, hv⟩ := exists_syntomic_arrows_pow_eq T.left hn u.toMul
    let O : ι → Over S := fun i ↦ Over.mk (g i ≫ T.hom)
    let g_over : ∀ i, O i ⟶ T := fun i ↦ Over.homMk (g i) rfl
    refine (syntomicTopology.over S).superset_covering (S := Sieve.ofArrows O g_over) ?_ ?_
    · rintro W f ⟨W₀, h, _, ⟨i⟩, rfl⟩
      obtain ⟨v_i, hv_i⟩ := hv i
      let v_O : Additive Γ((O i).left, ⊤)ˣ := Additive.ofMul v_i
      let v_O' : ToType (S.Gm.obj.obj (op (O i))) := v_O
      refine ⟨S.Gm.obj.map h.op v_O', ?_⟩
      rw [NatTrans.naturality_apply]
      have hpow : (S.powHom n).hom.app (op (O i)) v_O' = S.Gm.obj.map (g_over i).op u :=
        (S.powHom_app_apply n (O i) v_O).trans
          ((congrArg Additive.ofMul hv_i).trans (S.Gm_map_apply (g_over i) u).symm)
      rw [hpow, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    · rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
      exact Precoverage.generate_mem_toGrothendieck
        (ofArrows_mem_syntomicPrecoverage_iff.mpr ⟨hsurj, hsyn⟩)

/-- For `1 ≤ n`, the `n`-th power presheaf morphism `(S.powHom n).hom` on `𝔾_m` is unconditionally
locally surjective on the big fppf site `(Over S, fppfTopology.over S)`. -/
theorem isLocallySurjective_fppfOver_powHom (S : Scheme.{u}) {n : ℕ} (hn : 1 ≤ n) :
    Presheaf.IsLocallySurjective (fppfTopology.over S) (S.powHom n).hom where
  imageSieve_mem {T} u :=
    syntomicTopology_le_fppfTopology T.left
      ((isLocallySurjective_syntomicOver_powHom S hn).imageSieve_mem u)

/-- For `1 ≤ n`, the `n`-th power morphism `S.syntomicGmPowHom n` of sheaves on
`(Over S, syntomicTopology.over S)` is unconditionally locally surjective. -/
theorem isLocallySurjective_syntomicGmPowHom (S : Scheme.{u}) {n : ℕ} (hn : 1 ≤ n) :
    Sheaf.IsLocallySurjective (S.syntomicGmPowHom n) :=
  isLocallySurjective_syntomicOver_powHom S hn

/-- For `1 ≤ n`, the `n`-th power morphism `S.fppfGmPowHom n` of sheaves on
`(Over S, fppfTopology.over S)` is unconditionally locally surjective. -/
theorem isLocallySurjective_fppfGmPowHom (S : Scheme.{u}) {n : ℕ} (hn : 1 ≤ n) :
    Sheaf.IsLocallySurjective (S.fppfGmPowHom n) :=
  isLocallySurjective_fppfOver_powHom S hn

/-! ### 4. The Kummer Short Exact Sequence and Long Exact Cohomology Sequence on `S_ét` -/

private lemma exists_etale_arrows_pow_eq (S : Scheme.{u}) (U : S.Etale) {n : ℕ}
    (hn_pos : 1 ≤ n) (hn : IsUnit (n : Γ(S, ⊤))) (u : Γ(U.left, ⊤)ˣ) :
    ∃ (ι : Type u) (Z : ι → S.Etale) (g : ∀ i, Z i ⟶ U),
      Sieve.ofArrows Z g ∈ S.smallEtaleTopology U ∧
      ∀ i, ∃ v : Γ((Z i).left, ⊤)ˣ, v ^ n = Units.map (g i).left.appTop.hom.toMonoidHom u := by
  have : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  let 𝒰 := U.left.affineOpenCover
  let u_i : ∀ i : 𝒰.I₀, (𝒰.X i)ˣ := fun i ↦
    Units.map ((𝒰.f i).appTop ≫ (Scheme.ΓSpecIso (𝒰.X i)).hom).hom.toMonoidHom u
  let p_i : ∀ i : 𝒰.I₀,
      Spec (.of (AdjoinRoot (X ^ n - C (u_i i : 𝒰.X i)))) ⟶ Spec (𝒰.X i) := fun i ↦
    Spec.map (CommRingCat.ofHom (algebraMap (𝒰.X i) (AdjoinRoot (X ^ n - C (u_i i : 𝒰.X i)))))
  have hp_etale : ∀ i : 𝒰.I₀, Etale (p_i i) := fun i ↦ by
    have hunit_i : IsUnit (n : 𝒰.X i) := by
      have h1 := hn.map ((𝒰.f i ≫ U.hom).appTop ≫ (Scheme.ΓSpecIso (𝒰.X i)).hom).hom
      rwa [map_natCast] at h1
    have := isStandardEtale_adjoinRoot_X_pow_sub_C hn_pos hunit_i (u_i i)
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  have hZ_etale : ∀ i : 𝒰.I₀, Etale ((p_i i ≫ 𝒰.f i) ≫ U.hom) := fun i ↦ by
    have := hp_etale i
    exact MorphismProperty.comp_mem (@Etale) (p_i i ≫ 𝒰.f i) U.hom
      (MorphismProperty.comp_mem (@Etale) (p_i i) (𝒰.f i) inferInstance inferInstance) U.prop
  let Z : 𝒰.I₀ → S.Etale := fun i ↦ @Etale.mk S _ ((p_i i ≫ 𝒰.f i) ≫ U.hom) (hZ_etale i)
  let g : ∀ i : 𝒰.I₀, Z i ⟶ U := fun i ↦
    (Etale.forget S).preimage (Over.homMk (p_i i ≫ 𝒰.f i) rfl)
  have hg_left : ∀ i : 𝒰.I₀, (g i).left = p_i i ≫ 𝒰.f i := fun i ↦
    congrArg CommaMorphism.left ((Etale.forget S).map_preimage _)
  refine ⟨𝒰.I₀, Z, g, ?_, fun i ↦ ?_⟩
  · rw [ofArrows_mem_smallEtaleTopology_iff]; ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨i, y, rfl⟩ := 𝒰.openCover.exists_eq x
    obtain ⟨z, rfl⟩ := (surjective_specMap_adjoinRoot_X_pow_sub_C hn_pos (u_i i)).1 y
    exact ⟨i, z, by rw [hg_left i]; rfl⟩
  · obtain ⟨v_i, hv_i⟩ := lift_unit_spec_adjoinRoot (𝒰.f i) hn_pos u (u_i i) rfl
    have heq : Units.map (p_i i ≫ 𝒰.f i).appTop.hom.toMonoidHom u =
        Units.map (g i).left.appTop.hom.toMonoidHom u :=
      congrArg (fun (k : (Z i).left ⟶ U.left) ↦ Units.map k.appTop.hom.toMonoidHom u)
        (hg_left i).symm
    exact ⟨v_i, hv_i.trans heq⟩

/-- When `n : Γ(S, ⊤)` is a unit in `Γ(S, ⊤)`, the `n`-th power morphism `S.smallEtalePowHom n` is
locally surjective for the small étale topology on `S.Etale`. -/
theorem isLocallySurjective_smallEtalePowHom (S : Scheme.{u}) (n : ℕ)
    (hn : IsUnit (n : Γ(S, ⊤))) :
    Sheaf.IsLocallySurjective (S.smallEtalePowHom n) where
  imageSieve_mem {U} u := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have htop : Presheaf.imageSieve (S.smallEtalePowHom 0).hom u = ⊤ := by
        ext V i; simp only [Sieve.top_apply, iff_true, Presheaf.imageSieve_apply]
        obtain ⟨w, hw⟩ := hn.map (i.left ≫ U.hom).appTop.hom
        rw [Nat.cast_zero, map_zero] at hw
        have : Subsingleton Γ(V.left, ⊤) :=
          subsingleton_of_zero_eq_one ((mul_zero ↑w⁻¹).symm.trans (hw ▸ Units.inv_mul w))
        have : Subsingleton (Additive Γ(V.left, ⊤)ˣ) := inferInstance
        have : Subsingleton (ToType (S.smallEtaleGm.obj.obj (op V))) := ‹_›
        exact ⟨0, Subsingleton.elim _ _⟩
      exact htop ▸ S.smallEtaleTopology.top_mem U
    · obtain ⟨ι, Z, g, hcov, hv⟩ := exists_etale_arrows_pow_eq S U hn_pos hn u.toMul
      refine S.smallEtaleTopology.superset_covering ?_ hcov
      rintro W f ⟨W₀, h, _, ⟨i⟩, rfl⟩
      obtain ⟨v_i, hv_i⟩ := hv i
      let v_Z : Additive Γ((Z i).left, ⊤)ˣ := Additive.ofMul v_i
      let v_Z' : ToType (S.smallEtaleGm.obj.obj (op (Z i))) := v_Z
      refine ⟨S.smallEtaleGm.obj.map h.op v_Z', ?_⟩
      rw [NatTrans.naturality_apply]
      have hpow : (S.smallEtalePowHom n).hom.app (op (Z i)) v_Z' =
          S.smallEtaleGm.obj.map (g i).op u :=
        (S.smallEtalePowHom_app_apply n (Z i) v_Z).trans
          ((congrArg Additive.ofMul hv_i).trans (S.smallEtaleGm_map_apply (g i) u).symm)
      rw [hpow, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

/-- When `n : Γ(S, ⊤)` is a unit in `Γ(S, ⊤)`, `S.smallEtalePowHom n` is an epimorphism in
`Sheaf S.smallEtaleTopology AddCommGrpCat.{u}`. -/
theorem epi_smallEtalePowHom (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) :
    Epi (S.smallEtalePowHom n) :=
  have := isLocallySurjective_smallEtalePowHom S n hn; Sheaf.epi_of_isLocallySurjective _

/-- The Kummer short complex `μ_n ⟶ 𝔾_m ⟶ 𝔾_m` in `Sheaf S.smallEtaleTopology AddCommGrpCat.{u}`
for any scheme `S` and `n : ℕ`. -/
@[expose] def smallEtaleKummerShortComplex (S : Scheme.{u}) (n : ℕ) :
    ShortComplex (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :=
  ShortComplex.mk (S.smallEtaleMuToGm n) (S.smallEtalePowHom n)
    (S.smallEtaleMuToGm_comp_powHom n)

/-- Definitional equation for `smallEtaleKummerShortComplex`. -/
theorem smallEtaleKummerShortComplex_def (S : Scheme.{u}) (n : ℕ) :
    S.smallEtaleKummerShortComplex n = ShortComplex.mk (S.smallEtaleMuToGm n)
      (S.smallEtalePowHom n) (S.smallEtaleMuToGm_comp_powHom n) := rfl

/-- The first object of `S.smallEtaleKummerShortComplex n` is `S.smallEtaleMu n`. -/
@[simp, grind =] lemma smallEtaleKummerShortComplex_X₁ (S : Scheme.{u}) (n : ℕ) :
    (S.smallEtaleKummerShortComplex n).X₁ = S.smallEtaleMu n := rfl

/-- The second object of `S.smallEtaleKummerShortComplex n` is `S.smallEtaleGm`. -/
@[simp, grind =] lemma smallEtaleKummerShortComplex_X₂ (S : Scheme.{u}) (n : ℕ) :
    (S.smallEtaleKummerShortComplex n).X₂ = S.smallEtaleGm := rfl

/-- The third object of `S.smallEtaleKummerShortComplex n` is `S.smallEtaleGm`. -/
@[simp, grind =] lemma smallEtaleKummerShortComplex_X₃ (S : Scheme.{u}) (n : ℕ) :
    (S.smallEtaleKummerShortComplex n).X₃ = S.smallEtaleGm := rfl

/-- The first map of `S.smallEtaleKummerShortComplex n` is `S.smallEtaleMuToGm n`. -/
@[simp, grind =] lemma smallEtaleKummerShortComplex_f (S : Scheme.{u}) (n : ℕ) :
    (S.smallEtaleKummerShortComplex n).f = S.smallEtaleMuToGm n := rfl

/-- The second map of `S.smallEtaleKummerShortComplex n` is `S.smallEtalePowHom n`. -/
@[simp, grind =] lemma smallEtaleKummerShortComplex_g (S : Scheme.{u}) (n : ℕ) :
    (S.smallEtaleKummerShortComplex n).g = S.smallEtalePowHom n := rfl

/-- **The Kummer short exact sequence on `S_ét`.** When `n : Γ(S, ⊤)` is a unit in `Γ(S, ⊤)`,
`0 ⟶ μ_n ⟶ 𝔾_m ⟶ 𝔾_m ⟶ 0` is short exact in `Sheaf S.smallEtaleTopology AddCommGrpCat.{u}`. -/
theorem shortExact_smallEtaleKummerShortComplex (S : Scheme.{u}) (n : ℕ)
    (hn : IsUnit (n : Γ(S, ⊤))) :
    (S.smallEtaleKummerShortComplex n).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((S.smallEtaleKummerShortComplex n).exact_of_f_is_kernel (S.isLimitSmallEtaleMuKernelFork n))
    (S.instMonoSmallEtaleMuToGm n) (epi_smallEtalePowHom S n hn)

/-- For every scheme `S` and `n : ℕ`, the induced map `H^0(S_ét, μ_n) →+ H^0(S_ét, 𝔾_m)` on
degree-`0` étale cohomology is injective. -/
theorem injective_H0_map_smallEtaleMuToGm (S : Scheme.{u}) (n : ℕ) :
    Function.Injective (Sheaf.H.map (S.smallEtaleMuToGm n) 0) := fun x y hxy ↦ by
  let e := Sheaf.H.equiv₀ (S.smallEtaleMu n) (Etale.mkIdTerminal S)
  apply e.injective
  let x₀ : Additive (rootsOfUnity n Γ((Etale.mk (𝟙 S)).left, ⊤)) := e x
  let y₀ : Additive (rootsOfUnity n Γ((Etale.mk (𝟙 S)).left, ⊤)) := e y
  have heq : (S.smallEtaleMuToGm n).hom.app (op (Etale.mk (𝟙 S))) x₀ =
      (S.smallEtaleMuToGm n).hom.app (op (Etale.mk (𝟙 S))) y₀ := by
    change (S.smallEtaleMuToGm n).hom.app _ (e x) = (S.smallEtaleMuToGm n).hom.app _ (e y)
    rw [Sheaf.H.equiv₀_naturality, Sheaf.H.equiv₀_naturality, hxy]
  rw [S.smallEtaleMuToGm_app_apply n _ x₀, S.smallEtaleMuToGm_app_apply n _ y₀] at heq
  exact Additive.toMul.injective (Subtype.ext (Additive.ofMul.injective heq))

/-- Exactness at the first `H^0(S_ét, 𝔾_m)` term of the Kummer cohomology sequence: under
`IsUnit (n : Γ(S, ⊤))`, an element of `H^0(S_ét, 𝔾_m)` lies in the kernel of `(-)^n` if and only
if it lies in the image of `H^0(S_ét, μ_n)`. -/
theorem exact_H0_smallEtaleKummer (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤)))
    (x : S.smallEtaleGm.H 0) :
    Sheaf.H.map (S.smallEtalePowHom n) 0 x = 0 ↔
      ∃ z : (S.smallEtaleMu n).H 0, Sheaf.H.map (S.smallEtaleMuToGm n) 0 z = x :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    (Sheaf.H.longSequence_exact₂' (shortExact_smallEtaleKummerShortComplex S n hn) 0) x

/-- The 6-term low-degree Kummer long exact cohomology sequence
`H^0(μ_n) ⟶ H^0(𝔾_m) ⟶ H^0(𝔾_m) ⟶ H^1(μ_n) ⟶ H^1(𝔾_m) ⟶ H^1(𝔾_m)` in `AddCommGrpCat.{u}` when
`IsUnit (n : Γ(S, ⊤))`. -/
@[expose] def kummerLongExactSequence (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) :
    ComposableArrows AddCommGrpCat.{u} 5 :=
  Sheaf.H.longSequence (shortExact_smallEtaleKummerShortComplex S n hn) 0 1 rfl

/-- Exactness of `kummerLongExactSequence S n hn` in `AddCommGrpCat.{u}`. -/
theorem exact_kummerLongExactSequence (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) :
    (kummerLongExactSequence S n hn).Exact :=
  Sheaf.H.longSequence_exact (shortExact_smallEtaleKummerShortComplex S n hn) 0 1 rfl

/-- The Kummer connecting homomorphism `δ_n : Additive Γ(S, ⊤)ˣ →+ H^1(S_ét, μ_n)` induced by the
Kummer short exact sequence when `IsUnit (n : Γ(S, ⊤))`. -/
@[expose] def kummerDelta (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) :
    Additive Γ(S, ⊤)ˣ →+ (S.smallEtaleMu n).H 1 :=
  (Sheaf.H.δ (shortExact_smallEtaleKummerShortComplex S n hn) 0 1 rfl).comp
    S.smallEtaleGmH0AddEquiv.symm.toAddMonoidHom

/-- Definitional equation for `kummerDelta`. -/
theorem kummerDelta_def (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) : kummerDelta S n hn =
    (Sheaf.H.δ (shortExact_smallEtaleKummerShortComplex S n hn) 0 1 rfl).comp
      S.smallEtaleGmH0AddEquiv.symm.toAddMonoidHom := rfl

/-- Evaluation of `kummerDelta S n hn` via `Sheaf.H.δ` and `smallEtaleGmH0AddEquiv.symm`. -/
@[simp, grind =] lemma kummerDelta_apply (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤)))
    (u : Additive Γ(S, ⊤)ˣ) :
    kummerDelta S n hn u =
      Sheaf.H.δ (shortExact_smallEtaleKummerShortComplex S n hn) 0 1 rfl
        (S.smallEtaleGmH0AddEquiv.symm u) := rfl

/-- **Kernel of the Kummer connecting homomorphism.** Under `IsUnit (n : Γ(S, ⊤))`, a global unit
`u : Additive Γ(S, ⊤)ˣ` maps to `0` in `H^1(S_ét, μ_n)` under `kummerDelta S n hn` if and only if
`u.toMul` is an `n`-th power in `Γ(S, ⊤)ˣ`. -/
theorem kummerDelta_eq_zero_iff (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤)))
    (u : Additive Γ(S, ⊤)ˣ) :
    kummerDelta S n hn u = 0 ↔ ∃ v : Γ(S, ⊤)ˣ, v ^ n = u.toMul := by
  let hS := shortExact_smallEtaleKummerShortComplex S n hn
  let T₀ : S.Etale := Etale.mk (𝟙 S)
  refine ⟨fun hu ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · obtain ⟨x₂, hx₂⟩ := Sheaf.H.longSequence_equiv₀_exact₃ hS (Etale.mkIdTerminal S) u hu
    let x₂' : Additive Γ(T₀.left, ⊤)ˣ := x₂
    have hx₂'' : (S.smallEtalePowHom n).hom.app (op T₀) x₂' = u := hx₂
    exact ⟨x₂'.toMul, congrArg Additive.toMul ((S.smallEtalePowHom_app_apply n T₀ x₂').symm.trans
      hx₂'')⟩
  · let v₀ : Additive Γ(T₀.left, ⊤)ˣ := Additive.ofMul v
    let v₀' : (S.smallEtaleKummerShortComplex n).X₂.obj.obj (op T₀) := v₀
    have hu_eq : (S.smallEtaleKummerShortComplex n).g.hom.app (op T₀) v₀' = u :=
      (S.smallEtalePowHom_app_apply n T₀ v₀).trans (congrArg Additive.ofMul hv)
    let e₂ := Sheaf.H.equiv₀ (S.smallEtaleKummerShortComplex n).X₂ (Etale.mkIdTerminal S)
    let e₃ := Sheaf.H.equiv₀ (S.smallEtaleKummerShortComplex n).X₃ (Etale.mkIdTerminal S)
    refine ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Sheaf.H.longSequence_exact₃' hS 0 1 rfl) (e₃.symm u)).mpr ⟨e₂.symm v₀', ?_⟩
    exact (Sheaf.H.equiv₀_symm_naturality (Etale.mkIdTerminal S)
      (S.smallEtaleKummerShortComplex n).g v₀').trans (congrArg e₃.symm hu_eq)

/-- Subgroup-level characterization of `(kummerDelta S n hn).ker` as the image of the `n`-th power
endomorphism `(powMonoidHom n).toAdditive` on `Additive Γ(S, ⊤)ˣ`. -/
@[grind =]
theorem mem_ker_kummerDelta_iff (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤)))
    (u : Additive Γ(S, ⊤)ˣ) :
    u ∈ (kummerDelta S n hn).ker ↔
      u ∈ AddMonoidHom.range (powMonoidHom (α := Γ(S, ⊤)ˣ) n).toAdditive := by
  rw [AddMonoidHom.mem_ker, kummerDelta_eq_zero_iff, AddMonoidHom.mem_range]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨Additive.ofMul v, congrArg Additive.ofMul hv⟩,
    fun ⟨v, hv⟩ ↦ ⟨v.toMul, congrArg Additive.toMul hv⟩⟩

/-! ### 5. Explicit Non-Vacuity Over `Spec ℚ` and Characteristic-`2` Sharpness Over `𝔽₂(t)` -/

/-- Over `S = Spec (.of ℚ)`, the integer `2` is a unit in `Γ(Spec (.of ℚ), ⊤)`. -/
theorem isUnit_two_spec_rat : IsUnit (2 : Γ(Spec (.of ℚ), ⊤)) := by
  have h2 := (show IsUnit ((2 : ℕ) : ℚ) by norm_num).map (Scheme.ΓSpecIso (.of ℚ)).inv.hom
  rwa [map_natCast, Nat.cast_two] at h2

/-- Over `S = Spec (.of ℚ)` with `n = 2`, the global unit `-1` maps under `kummerDelta` to a
nonzero cohomology class in `H^1_ét(Spec ℚ, μ_2)`. -/
theorem kummerDelta_neg_one_spec_rat_ne_zero :
    let u_neg1 : Γ(Spec (.of ℚ), ⊤)ˣ :=
      Units.map (Scheme.ΓSpecIso (.of ℚ)).inv.hom.toMonoidHom (-1 : ℚˣ)
    kummerDelta (Spec (.of ℚ)) 2 isUnit_two_spec_rat (Additive.ofMul u_neg1) ≠ 0 := by
  intro u_neg1 h0
  obtain ⟨v, hv⟩ :=
    (kummerDelta_eq_zero_iff (Spec (.of ℚ)) 2 isUnit_two_spec_rat (Additive.ofMul u_neg1)).mp h0
  let q : ℚ := (Scheme.ΓSpecIso (.of ℚ)).hom v.val
  have hq : q ^ 2 = -1 := by
    have hv' := congrArg ((Scheme.ΓSpecIso (.of ℚ)).hom) (congrArg Units.val hv)
    simpa [q, u_neg1, Units.val_pow_eq_pow_val, map_pow] using hv'
  linarith [sq_nonneg q]

/-- The degree-`1` étale cohomology group `H^1_ét(Spec ℚ, μ_2)` is nontrivial. -/
theorem nontrivial_H1_smallEtaleMu_two_spec_rat :
    Nontrivial (((Spec (.of ℚ)).smallEtaleMu 2).H 1) :=
  ⟨⟨_, 0, kummerDelta_neg_one_spec_rat_ne_zero⟩⟩

/-- Over `S = Spec (.of (RatFunc (ZMod 2)))` in characteristic `2`, the integer `2` is not a unit
in `Γ(S, ⊤)`. -/
theorem not_isUnit_two_spec_ratFunc_zmod2 :
    ¬ IsUnit (2 : Γ(Spec (.of (RatFunc (ZMod 2))), ⊤)) := fun h2 ↦ by
  have h2' : IsUnit ((Scheme.ΓSpecIso (.of (RatFunc (ZMod 2)))).hom.hom (2 : ℕ)) :=
    Nat.cast_two (R := Γ(Spec (.of (RatFunc (ZMod 2))), ⊤)) ▸
      h2.map (Scheme.ΓSpecIso (.of (RatFunc (ZMod 2)))).hom.hom
  rw [map_natCast, CharP.cast_eq_zero (RatFunc (ZMod 2)) 2] at h2'; exact not_isUnit_zero h2'

/-- Over `S = Spec (.of (RatFunc (ZMod 2)))` in characteristic `2`, the squaring morphism
`smallEtalePowHom S 2` on `𝔾_m` is not locally surjective for the small étale topology. -/
theorem not_isLocallySurjective_smallEtalePowHom_two_ratFunc_zmod2 :
    ¬ Sheaf.IsLocallySurjective
      ((Spec (.of (RatFunc (ZMod 2)))).smallEtalePowHom 2) := by
  intro hsurj; let F := RatFunc (ZMod 2); let S₀ := Spec (.of F)
  let T₀ : S₀.Etale := Etale.mk (𝟙 S₀)
  let u_t : Γ(T₀.left, ⊤)ˣ := Units.map (Scheme.ΓSpecIso (.of F)).inv.hom.toMonoidHom
    (Units.mk0 (RatFunc.X : F) RatFunc.X_ne_zero)
  let u₀ : Additive Γ(T₀.left, ⊤)ˣ := Additive.ofMul u_t
  let u₀' : ToType (S₀.smallEtaleGm.obj.obj (op T₀)) := u₀
  have : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : RepresentablyFlat (Etale.forget S₀) := flat_of_preservesFiniteLimits _
  have hpush : Sieve.overEquiv ((Etale.forget S₀).obj T₀)
      ((Presheaf.imageSieve (S₀.smallEtalePowHom 2).hom u₀').functorPushforward
        (Etale.forget S₀)) ∈ etaleTopology S₀ :=
    (CoverPreserving.of_isContinuous (Etale.forget S₀) S₀.smallEtaleTopology
      (etaleTopology.over S₀)).cover_preserve (hsurj.imageSieve_mem (U := T₀) u₀')
  obtain ⟨𝒰, hle⟩ :=
    (mem_grothendieckTopology_iff (P := (@Etale : MorphismProperty Scheme.{0}))).mp hpush
  obtain ⟨hsurj_U, het_U⟩ := (ofArrows_mem_precoverage_iff @Etale).mp 𝒰.mem₀
  obtain ⟨i, w, -⟩ := hsurj_U (IsLocalRing.closedPoint F)
  have : Nonempty (𝒰.X i) := ⟨w⟩; have : Etale (𝒰.f i) := het_U i
  let Z : S₀.Etale := @Etale.mk S₀ (𝒰.X i) (𝒰.f i ≫ T₀.hom)
    (MorphismProperty.comp_mem (@Etale) (𝒰.f i) T₀.hom inferInstance T₀.prop)
  let g_over : (Etale.forget S₀).obj Z ⟶ (Etale.forget S₀).obj T₀ := Over.homMk (𝒰.f i) rfl
  let g : Z ⟶ T₀ := (Etale.forget S₀).preimage g_over
  have hg_map : (Etale.forget S₀).map g = g_over := (Etale.forget S₀).map_preimage g_over
  have hg_push : ((Presheaf.imageSieve (S₀.smallEtalePowHom 2).hom u₀').arrows.functorPushforward
      (Etale.forget S₀)) ((Etale.forget S₀).map g) := hg_map.symm ▸
    (Sieve.overEquiv_iff (Y := (Etale.forget S₀).obj T₀)
      ((Presheaf.imageSieve (S₀.smallEtalePowHom 2).hom u₀').functorPushforward
        (Etale.forget S₀)) (f := 𝒰.f i)).mp (hle (𝒰.X i) (𝒰.f i) ⟨i⟩)
  obtain ⟨v, hv⟩ :=
    (Sieve.mem_functorPushforward_iff_of_full_of_faithful (Etale.forget S₀) _ g).mp hg_push
  let v₀ : Additive Γ(Z.left, ⊤)ˣ := v
  have hg_left : g.left = 𝒰.f i := congrArg CommaMorphism.left hg_map
  have hv' : (S₀.smallEtalePowHom 2).hom.app (op Z) v₀ = S₀.smallEtaleGm.obj.map g.op u₀ := hv
  rw [S₀.smallEtalePowHom_app_apply 2 Z v₀, S₀.smallEtaleGm_map_apply g u₀] at hv'
  have hval : (v₀.toMul : Γ(Z.left, ⊤)) ^ 2 =
      (𝒰.f i).appTop ((Scheme.ΓSpecIso (.of F)).inv RatFunc.X) :=
    (congrArg Units.val (Additive.ofMul.injective hv')).trans
      (congrArg (fun (k : Z.left ⟶ T₀.left) ↦ k.appTop u_t.val) hg_left)
  exact (𝒰.f i).not_isSquare_appTop_ratFunc_X_of_etale
    ⟨v₀.toMul.val, hval.symm.trans (sq (v₀.toMul : Γ(Z.left, ⊤)))⟩

/-- Over `Spec 𝔽₂(t)`, `smallEtalePowHom _ 2` is not an epimorphism of small étale sheaves. -/
theorem not_epi_smallEtalePowHom_two_ratFunc_zmod2 :
    ¬ Epi ((Spec (.of (RatFunc (ZMod 2)))).smallEtalePowHom 2) := fun hepi ↦
  not_isLocallySurjective_smallEtalePowHom_two_ratFunc_zmod2
    ((Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{0}
      ((Spec (.of (RatFunc (ZMod 2)))).smallEtalePowHom 2)).mpr hepi)

/-- Over `Spec 𝔽₂(t)`, `smallEtaleKummerShortComplex _ 2` is not short exact. -/
theorem not_shortExact_smallEtaleKummerShortComplex_two_ratFunc_zmod2 :
    ¬ ((Spec (.of (RatFunc (ZMod 2)))).smallEtaleKummerShortComplex 2).ShortExact :=
  fun hS ↦ not_epi_smallEtalePowHom_two_ratFunc_zmod2 hS.epi_g

end AlgebraicGeometry.Scheme
