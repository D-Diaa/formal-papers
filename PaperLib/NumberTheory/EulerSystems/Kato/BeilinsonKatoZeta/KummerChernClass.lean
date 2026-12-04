/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta.ModularMilnorK2
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Real
public import TauCeti.FieldTheory.GaloisCohomology.Steinberg
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality

import Mathlib.Tactic.NormNum

/-!
# Galois–Étale Kummer–Chern Symbol Map and Beilinson–Kato Cohomology Classes

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module builds the
genuine unconditional Galois/étale Kummer–Chern symbol homomorphism from Milnor $K_2$ to
continuous Galois cohomology with Tate-twist coefficients $\mu_n^{\otimes 2}$ and its $p$-adic
projective limit $\varprojlim_r H^2(G_K, \mu_{p^r}^{\otimes 2})$, and evaluates it on the
algebraic Beilinson–Kato zeta elements on $K(Y_1(L))$, following J. Tate (*Invent. Math.* **36**,
1976) and K. Kato (*Astérisque* **295**, 2004, §§1.5, 8.4):

1. **Universal Galois–Chern Symbol Map $K_2^{\mathrm{M}}(K) \to H^2(G_K, P)$**
   (`galoisChernSymbol`, `galoisChernSymbol_symbol₂`, `galoisChernSymbol_skew_flip`,
   `explicitCoeff2_galoisChernSymbol`, `explicitCoeff2_galoisChernSymbol_levelChange`,
   `explicitMap2_galoisChernSymbol`):
   descends the Kummer cup product $(u, v) \mapsto (u) \smile_\mu (v) \in H^2(G_K, P)$ through
   Tate's Steinberg relation (`TauCeti.explicitCup11_kummerMap_eq_zero_of_add_eq_one`) via
   `MilnorKTheory.liftDegreeTwo`, and proves skew-symmetry, naturality in target coefficient maps,
   exact level-change compatibility along $m \mid n$, and exact functoriality under arbitrary
   field extensions $K \hookrightarrow L$.
2. **Canonical Discrete Tate Twist $\mu_n^{\otimes 2}$ and $p$-Adic Projective System**
   (`TateTwistTwo`, `tateTwistTwoPairing`, `tateTwistTwoLift`, `tateTwistTwoPow`,
   `tateTwistTwoBaseChange`, `galoisChernTateTwist`,
   `explicitCoeff2_tateTwistTwoPow_galoisChernTateTwist`, `explicitMap2_galoisChernTateTwist`,
   `PadicH2TateTwistTwo`, `galoisChernPadic`, `galoisChernPadic_baseChange`):
   constructs the discrete continuous $G_K$-module
   $\mu_n^{\otimes 2} = \mu_n(K^s) \otimes_{\mathbb{Z}} \mu_n(K^s)$ with diagonal Galois action,
   establishes its universal equivariant pairing property, and assembles the canonical $p$-adic
   projective Galois–Chern symbol
   $K_2^{\mathrm{M}}(K) \to \varprojlim_r H^2(G_K, \mu_{p^r}^{\otimes 2})$.
3. **Beilinson–Kato Galois/Étale Chern Classes on $K(Y_1(L))$**
   (`beilinsonKatoChernModN`, `beilinsonKatoChernModN_levelChange`, `beilinsonKatoChernPadic`,
   `beilinsonKatoChernPadic_skew`, `beilinsonKatoChernPadic_diag_two_torsion`,
   `beilinsonKatoChernPadic_neg_left`, `beilinsonKatoChernPadic_neg_right`,
   `beilinsonKatoChernPadic_add_mul_left`, `beilinsonKatoChernPadic_add_mul_right`,
   `beilinsonKatoChernPadic_smoothing_left`, `beilinsonKatoChernPadic_smoothing_right`,
   `y1FunctionFieldDiamondAut`, `beilinsonKatoZetaField_diamond_pullback`,
   `beilinsonKatoChernPadic_baseChange`, `beilinsonKatoChernPadic_diamond_map`):
   evaluates the mod-$n$ and $p$-adic Chern maps on `beilinsonKatoZetaField`, proving exact
   level-change compatibility, skew-symmetry, diagonal $2$-torsion, evenness, mod-$L$ periodicity,
   Kato's $(c_1, c_2)$ / $(d_1, d_2)$-smoothing compatibility, base-change functoriality, and
   diamond equivariance on $K(Y_1(L))$.
4. **Comparison with the Mod-$2$ Kummer Cup and Non-Triviality Witnesses**
   (`mu2ToTrivialF2Pairing`, `galoisChernSymbol_mu2_eq_trivialF2Cup`,
   `galoisChernTateTwist_real_neg_one_ne_zero`, `galoisChernPadic_real_two_neg_one_ne_zero`,
   `galoisChernTateTwist_neg_one_ne_zero_of_algebra_real`,
   `galoisChernTateTwist_rat_neg_one_ne_zero`, `galoisChernPadic_rat_two_neg_one_ne_zero`):
   identifies the mod-$2$ Galois–Chern symbol with `trivialF2TopPairing.cup 1 1` on
   `TauCeti.kummerClass`, proving unconditionally that `galoisChernTateTwist` and the $2$-adic
   projective limit `galoisChernPadic` are strictly non-trivial over both $\mathbb{R}$ and
   $\mathbb{Q}$.
-/

public section

noncomputable section

open CategoryTheory MilnorKTheory TauCeti TauCeti.ContCohomology
open _root_.ContinuousCohomology
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
open scoped TensorProduct

namespace PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

universe u v

/-! ### 1. Universal Galois–Chern Symbol Homomorphism $K_2^{\mathrm{M}}(K) \to H^2(G_K, P)$ -/

section UniversalGaloisChern

/-- Additive Kummer homomorphism `Additive Kˣ →+ H1 (AbsoluteGaloisGroup K) (KummerCoeff K n)`. -/
private def kummerAddHom (K : Type u) [Field K] (n : ℕ) (hn : IsUnit (n : K)) :
    Additive Kˣ →+ H1 (AbsoluteGaloisGroup K) (KummerCoeff K n) where
  toFun u := (kummerMap K n hn (Additive.toMul u)).toAdd
  map_zero' := by rw [toMul_zero, map_one, toAdd_one]
  map_add' u₁ u₂ := by rw [toMul_add, map_mul, toAdd_mul]

/-- The biadditive Kummer cup pairing on `Additive Kˣ` into `H2 (AbsoluteGaloisGroup K) P`,
sending `(log u, log v) ↦ (u) ⌣_μ (v)`. -/
private def kummerCupBilin (K : Type u) [Field K] (n : ℕ) (hn : IsUnit (n : K))
    (P : Type*) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (AbsoluteGaloisGroup K) P] [ContinuousSMul (AbsoluteGaloisGroup K) P]
    (μ : KummerCoeff K n →+ KummerCoeff K n →+ P)
    (hμ : ∀ (g : AbsoluteGaloisGroup K) (x y : KummerCoeff K n),
      μ (g • x) (g • y) = g • μ x y) :
    Additive Kˣ →+ Additive Kˣ →+ H2 (AbsoluteGaloisGroup K) P :=
  let κ := kummerAddHom K n hn
  let cup := explicitCup11 (AbsoluteGaloisGroup K) (KummerCoeff K n) (KummerCoeff K n) P μ
    continuous_of_discreteTopology hμ
  ((cup.comp κ).flip.comp κ).flip

/-- **Universal Galois–Chern Symbol Homomorphism** $K_2^{\mathrm{M}}(K) \to H^2(G_K, P)$:
for any field `K`, modulus `n` invertible in `K`, discrete `G_K`-module `P`, and equivariant
biadditive pairing `μ : μ_n × μ_n → P`, descends the Kummer cup product `(u, v) ↦ (u) ⌣_μ (v)`
through Tate's Steinberg relation. -/
def galoisChernSymbol (K : Type u) [Field K] (n : ℕ) (hn : IsUnit (n : K))
    (P : Type*) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (AbsoluteGaloisGroup K) P] [ContinuousSMul (AbsoluteGaloisGroup K) P]
    (μ : KummerCoeff K n →+ KummerCoeff K n →+ P)
    (hμ : ∀ (g : AbsoluteGaloisGroup K) (x y : KummerCoeff K n),
      μ (g • x) (g • y) = g • μ x y) :
    MilnorKGroup K 2 →+ H2 (AbsoluteGaloisGroup K) P :=
  MilnorKTheory.liftDegreeTwo (kummerCupBilin K n hn P μ hμ) fun u v huv ↦ by
    change explicitCup11 (AbsoluteGaloisGroup K) (KummerCoeff K n) (KummerCoeff K n) P μ
        continuous_of_discreteTopology hμ
        (kummerMap K n hn u).toAdd (kummerMap K n hn v).toAdd = 0
    exact explicitCup11_kummerMap_eq_zero_of_add_eq_one μ hμ hn huv

/-- Evaluation of `galoisChernSymbol` on a Milnor Steinberg symbol `{u, v}` equals the explicit
`(1, 1)` Kummer cup product `(u) ⌣_μ (v)`. -/
@[simp]
theorem galoisChernSymbol_symbol₂ (K : Type u) [Field K] (n : ℕ) (hn : IsUnit (n : K))
    (P : Type*) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (AbsoluteGaloisGroup K) P] [ContinuousSMul (AbsoluteGaloisGroup K) P]
    (μ : KummerCoeff K n →+ KummerCoeff K n →+ P)
    (hμ : ∀ (g : AbsoluteGaloisGroup K) (x y : KummerCoeff K n),
      μ (g • x) (g • y) = g • μ x y)
    (u v : Kˣ) :
    galoisChernSymbol K n hn P μ hμ (symbol₂ u v) =
      explicitCup11 (AbsoluteGaloisGroup K) (KummerCoeff K n) (KummerCoeff K n) P μ
        continuous_of_discreteTopology hμ
        (kummerMap K n hn u).toAdd (kummerMap K n hn v).toAdd :=
  MilnorKTheory.liftDegreeTwo_symbol₂ _ _ u v

/-- **Graded Skew-Commutativity of the Galois–Chern Symbol**:
`c_{2, μ}({u, v}) = -c_{2, μ.flip}({v, u})` in `H²(G_K, P)`. -/
theorem galoisChernSymbol_skew_flip (K : Type u) [Field K] (n : ℕ) (hn : IsUnit (n : K))
    (P : Type*) [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (AbsoluteGaloisGroup K) P] [ContinuousSMul (AbsoluteGaloisGroup K) P]
    (μ : KummerCoeff K n →+ KummerCoeff K n →+ P)
    (hμ : ∀ (g : AbsoluteGaloisGroup K) (x y : KummerCoeff K n),
      μ (g • x) (g • y) = g • μ x y)
    (u v : Kˣ) :
    galoisChernSymbol K n hn P μ hμ (symbol₂ u v) =
      -galoisChernSymbol K n hn P μ.flip (μ.flip_map_smul hμ) (symbol₂ v u) := by
  rw [galoisChernSymbol_symbol₂, galoisChernSymbol_symbol₂]
  exact explicitCup11_eq_neg_flip (AbsoluteGaloisGroup K) (KummerCoeff K n) (KummerCoeff K n) P μ
    continuous_of_discreteTopology hμ (kummerMap K n hn u).toAdd (kummerMap K n hn v).toAdd

/-- **Naturality in the Target Coefficient Module**: pushing `galoisChernSymbol` forward along an
equivariant map `fP : P →+[G_K] P'` intertwining `μ` and `μ'` gives `galoisChernSymbol` for `μ'`. -/
theorem explicitCoeff2_galoisChernSymbol (K : Type u) [Field K] (n : ℕ) (hn : IsUnit (n : K))
    {P P' : Type*} [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (AbsoluteGaloisGroup K) P] [ContinuousSMul (AbsoluteGaloisGroup K) P]
    [AddCommGroup P'] [TopologicalSpace P'] [DiscreteTopology P']
    [DistribMulAction (AbsoluteGaloisGroup K) P'] [ContinuousSMul (AbsoluteGaloisGroup K) P']
    (μ : KummerCoeff K n →+ KummerCoeff K n →+ P)
    (hμ : ∀ (g : AbsoluteGaloisGroup K) (x y : KummerCoeff K n),
      μ (g • x) (g • y) = g • μ x y)
    (μ' : KummerCoeff K n →+ KummerCoeff K n →+ P')
    (hμ' : ∀ (g : AbsoluteGaloisGroup K) (x y : KummerCoeff K n),
      μ' (g • x) (g • y) = g • μ' x y)
    (fP : P →+[AbsoluteGaloisGroup K] P')
    (hpair : ∀ x y : KummerCoeff K n, fP (μ x y) = μ' x y)
    (z : MilnorKGroup K 2) :
    explicitCoeff2 (AbsoluteGaloisGroup K) P fP continuous_of_discreteTopology
        (galoisChernSymbol K n hn P μ hμ z) =
      galoisChernSymbol K n hn P' μ' hμ' z := by
  suffices h :
      (explicitCoeff2 (AbsoluteGaloisGroup K) P fP continuous_of_discreteTopology).comp
          (galoisChernSymbol K n hn P μ hμ) =
        galoisChernSymbol K n hn P' μ' hμ' from
    DFunLike.congr_fun h z
  refine MilnorKTheory.hom_ext_symbol₂ fun u v ↦ ?_
  simp only [AddMonoidHom.comp_apply, galoisChernSymbol_symbol₂]
  have hid :
      explicitCoeff1 (AbsoluteGaloisGroup K) (KummerCoeff K n)
        (DistribMulActionHom.id (AbsoluteGaloisGroup K)) continuous_of_discreteTopology =
      AddMonoidHom.id _ := by
    ext c
    simp
  rw [explicitCoeff2_explicitCup11 (AbsoluteGaloisGroup K) (KummerCoeff K n) (KummerCoeff K n) P
      (KummerCoeff K n) (KummerCoeff K n) P' μ continuous_of_discreteTopology hμ μ'
      continuous_of_discreteTopology hμ' (DistribMulActionHom.id _) (DistribMulActionHom.id _) fP
      continuous_of_discreteTopology continuous_of_discreteTopology continuous_of_discreteTopology
      hpair, hid]
  rfl

/-- **Exact Level-Change Compatibility (`m ∣ n`) of the Galois–Chern Symbol**:
for `m ∣ n` and an equivariant map `fP : P →+[G_K] P'` intertwining `μ` and `μ'` along
`kummerCoeffPow K h : μ_n → μ_m`, `explicitCoeff2 fP` carries `galoisChernSymbol` at level `n` to
`galoisChernSymbol` at level `m`. -/
theorem explicitCoeff2_galoisChernSymbol_levelChange (K : Type u) [Field K] {m n : ℕ}
    (h : m ∣ n) (hn : IsUnit (n : K))
    {P P' : Type*} [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (AbsoluteGaloisGroup K) P] [ContinuousSMul (AbsoluteGaloisGroup K) P]
    [AddCommGroup P'] [TopologicalSpace P'] [DiscreteTopology P']
    [DistribMulAction (AbsoluteGaloisGroup K) P'] [ContinuousSMul (AbsoluteGaloisGroup K) P']
    (μ : KummerCoeff K n →+ KummerCoeff K n →+ P)
    (hμ : ∀ (g : AbsoluteGaloisGroup K) (x y : KummerCoeff K n),
      μ (g • x) (g • y) = g • μ x y)
    (μ' : KummerCoeff K m →+ KummerCoeff K m →+ P')
    (hμ' : ∀ (g : AbsoluteGaloisGroup K) (x y : KummerCoeff K m),
      μ' (g • x) (g • y) = g • μ' x y)
    (fP : P →+[AbsoluteGaloisGroup K] P')
    (hpair : ∀ x y : KummerCoeff K n,
      fP (μ x y) = μ' (kummerCoeffPow K h x) (kummerCoeffPow K h y))
    (z : MilnorKGroup K 2) :
    explicitCoeff2 (AbsoluteGaloisGroup K) P fP continuous_of_discreteTopology
        (galoisChernSymbol K n hn P μ hμ z) =
      galoisChernSymbol K m (isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hn) P' μ' hμ' z := by
  suffices heq :
      (explicitCoeff2 (AbsoluteGaloisGroup K) P fP continuous_of_discreteTopology).comp
          (galoisChernSymbol K n hn P μ hμ) =
        galoisChernSymbol K m (isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hn) P' μ' hμ' from
    DFunLike.congr_fun heq z
  refine MilnorKTheory.hom_ext_symbol₂ fun u v ↦ ?_
  simp only [AddMonoidHom.comp_apply, galoisChernSymbol_symbol₂]
  rw [explicitCoeff2_explicitCup11 (AbsoluteGaloisGroup K) (KummerCoeff K n) (KummerCoeff K n) P
      (KummerCoeff K m) (KummerCoeff K m) P' μ continuous_of_discreteTopology hμ μ'
      continuous_of_discreteTopology hμ' (kummerCoeffPow K h) (kummerCoeffPow K h) fP
      continuous_of_discreteTopology continuous_of_discreteTopology continuous_of_discreteTopology
      hpair,
    explicitCoeff1_kummerCoeffPow_kummerMap hn h u,
    explicitCoeff1_kummerCoeffPow_kummerMap hn h v]

/-- **Exact Base-Change Functoriality Along an Arbitrary Field Extension**:
given `[Algebra K L]` and an embedding `τ : SeparableClosure K →ₐ[K] SeparableClosure L`,
pulling `galoisChernSymbol` back along `(absoluteGaloisGroupMap τ, fP)` agrees with pushing
`K_2^M(K)` forward along `algebraMap K L`. -/
theorem explicitMap2_galoisChernSymbol {K : Type u} [Field K] {L : Type v} [Field L]
    [Algebra K L] (n : ℕ) (hn : IsUnit (n : K))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    {P P' : Type*} [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (AbsoluteGaloisGroup K) P] [ContinuousSMul (AbsoluteGaloisGroup K) P]
    [AddCommGroup P'] [TopologicalSpace P'] [DiscreteTopology P']
    [DistribMulAction (AbsoluteGaloisGroup L) P'] [ContinuousSMul (AbsoluteGaloisGroup L) P']
    (μ : KummerCoeff K n →+ KummerCoeff K n →+ P)
    (hμ : ∀ (g : AbsoluteGaloisGroup K) (x y : KummerCoeff K n),
      μ (g • x) (g • y) = g • μ x y)
    (μ' : KummerCoeff L n →+ KummerCoeff L n →+ P')
    (hμ' : ∀ (g : AbsoluteGaloisGroup L) (x y : KummerCoeff L n),
      μ' (g • x) (g • y) = g • μ' x y)
    (fP : P →+ P')
    (hfP : ∀ (g : AbsoluteGaloisGroup L) (x : P), fP (absoluteGaloisGroupMap τ g • x) = g • fP x)
    (hpair : ∀ x y : KummerCoeff K n,
      fP (μ x y) = μ' (kummerCoeffBaseChange n τ x) (kummerCoeffBaseChange n τ y))
    (z : MilnorKGroup K 2) :
    explicitMap2 (AbsoluteGaloisGroup K) P (AbsoluteGaloisGroup L) P'
        (absoluteGaloisGroupMap τ) fP continuous_of_discreteTopology hfP
        (galoisChernSymbol K n hn P μ hμ z) =
      galoisChernSymbol L n (by simpa using hn.map (algebraMap K L)) P' μ' hμ'
        (MilnorKGroup.map 2 (algebraMap K L) z) := by
  suffices heq :
      (explicitMap2 (AbsoluteGaloisGroup K) P (AbsoluteGaloisGroup L) P'
          (absoluteGaloisGroupMap τ) fP continuous_of_discreteTopology hfP).comp
          (galoisChernSymbol K n hn P μ hμ) =
        (galoisChernSymbol L n (by simpa using hn.map (algebraMap K L)) P' μ' hμ').comp
          (MilnorKGroup.map 2 (algebraMap K L)) from
    DFunLike.congr_fun heq z
  refine MilnorKTheory.hom_ext_symbol₂ fun u v ↦ ?_
  simp only [AddMonoidHom.comp_apply, MilnorKGroup.map_symbol₂, galoisChernSymbol_symbol₂]
  rw [explicitMap2_explicitCup11 (AbsoluteGaloisGroup K) (KummerCoeff K n) (KummerCoeff K n) P μ
      continuous_of_discreteTopology hμ (AbsoluteGaloisGroup L) (KummerCoeff L n)
      (KummerCoeff L n) P' μ' continuous_of_discreteTopology hμ' (absoluteGaloisGroupMap τ)
      (kummerCoeffBaseChange n τ) (kummerCoeffBaseChange n τ) fP
      continuous_of_discreteTopology continuous_of_discreteTopology continuous_of_discreteTopology
      (kummerCoeffBaseChange_smul n τ) (kummerCoeffBaseChange_smul n τ) hfP hpair,
    explicitMap1_kummerMap n τ hn u, explicitMap1_kummerMap n τ hn v]

end UniversalGaloisChern

/-! ### 2. Canonical Discrete Tate Twist $\mu_n^{\otimes 2}$ and $p$-Adic Projective Limit -/

section TateTwistAndPadicLimit

/-- **Canonical Discrete Tate Twist $\mu_n^{\otimes 2} = \mu_n(K^s)^{\otimes 2}$**:
carries the diagonal `AbsoluteGaloisGroup K`-action and the discrete topology as a standalone
carrier, avoiding global instance conflicts on `TensorProduct`. -/
@[ext]
structure TateTwistTwo (K : Type u) [Field K] (n : ℕ) where
  /-- Underlying tensor product element in `μ_n(K^s) ⊗_ℤ μ_n(K^s)`. -/
  val : TensorProduct ℤ (KummerCoeff K n) (KummerCoeff K n)

namespace TateTwistTwo

variable {K : Type u} [Field K] {n : ℕ}

instance : Zero (TateTwistTwo K n) := ⟨⟨0⟩⟩
instance : Add (TateTwistTwo K n) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (TateTwistTwo K n) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (TateTwistTwo K n) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (TateTwistTwo K n) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance : SMul ℤ (TateTwistTwo K n) := ⟨fun k x ↦ ⟨k • x.val⟩⟩

@[simp] theorem zero_val : (0 : TateTwistTwo K n).val = 0 := rfl
@[simp] theorem add_val (x y : TateTwistTwo K n) : (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val (x : TateTwistTwo K n) : (-x).val = -x.val := rfl
@[simp] theorem sub_val (x y : TateTwistTwo K n) : (x - y).val = x.val - y.val := rfl
@[simp] theorem nsmul_val (k : ℕ) (x : TateTwistTwo K n) : (k • x).val = k • x.val := rfl
@[simp] theorem zsmul_val (k : ℤ) (x : TateTwistTwo K n) : (k • x).val = k • x.val := rfl

instance : AddCommGroup (TateTwistTwo K n) :=
  Function.Injective.addCommGroup TateTwistTwo.val (fun _ _ h ↦ TateTwistTwo.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : TopologicalSpace (TateTwistTwo K n) := ⊥

instance : DiscreteTopology (TateTwistTwo K n) := ⟨rfl⟩

/-- Diagonal `AbsoluteGaloisGroup K`-action on `μ_n(K^s) ⊗_ℤ μ_n(K^s)`, acting as
`g • (x ⊗ₜ y) = (g • x) ⊗ₜ (g • y)`. -/
@[expose] def diagAction (g : AbsoluteGaloisGroup K) :
    TensorProduct ℤ (KummerCoeff K n) (KummerCoeff K n) →ₗ[ℤ]
      TensorProduct ℤ (KummerCoeff K n) (KummerCoeff K n) :=
  let act : KummerCoeff K n →ₗ[ℤ] KummerCoeff K n :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun x ↦ g • x
        map_zero' := smul_zero g
        map_add' := smul_add g }
  TensorProduct.map act act

instance : DistribMulAction (AbsoluteGaloisGroup K) (TateTwistTwo K n) where
  smul g x := ⟨diagAction g x.val⟩
  one_smul x := by
    ext
    change diagAction (1 : AbsoluteGaloisGroup K) x.val = x.val
    induction x.val using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [diagAction]
      change ((1 : AbsoluteGaloisGroup K) • a) ⊗ₜ[ℤ] ((1 : AbsoluteGaloisGroup K) • b) = a ⊗ₜ[ℤ] b
      rw [one_smul, one_smul]
    | add y z ihy ihz => rw [map_add, ihy, ihz]
  mul_smul g h x := by
    ext
    change diagAction (g * h) x.val = diagAction g (diagAction h x.val)
    induction x.val using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [diagAction]
      change ((g * h) • a) ⊗ₜ[ℤ] ((g * h) • b) = (g • (h • a)) ⊗ₜ[ℤ] (g • (h • b))
      rw [mul_smul, mul_smul]
    | add y z ihy ihz => rw [map_add, map_add, map_add, ihy, ihz]
  smul_zero g := by ext; exact map_zero (diagAction g)
  smul_add g x y := by ext; exact map_add (diagAction g) x.val y.val

/-- Pure-tensor action formula `g • ⟨a ⊗ₜ b⟩ = ⟨(g • a) ⊗ₜ (g • b)⟩`. -/
@[simp]
theorem smul_tmul (g : AbsoluteGaloisGroup K) (a b : KummerCoeff K n) :
    g • (⟨a ⊗ₜ[ℤ] b⟩ : TateTwistTwo K n) = ⟨(g • a) ⊗ₜ[ℤ] (g • b)⟩ := by
  ext
  exact TensorProduct.map_tmul _ _ a b

/-- **`μ_n^{⊗ 2}` is a discrete continuous `G_K`-module**: every tensor element has open
stabilizer in `AbsoluteGaloisGroup K`. -/
instance : ContinuousSMul (AbsoluteGaloisGroup K) (TateTwistTwo K n) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun x ↦ ?_
  rcases x with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    have ha : IsOpen ((MulAction.stabilizer (AbsoluteGaloisGroup K) a :
        Subgroup (AbsoluteGaloisGroup K)) : Set (AbsoluteGaloisGroup K)) :=
      continuousSMul_iff_stabilizer_isOpen.1 inferInstance a
    have hb : IsOpen ((MulAction.stabilizer (AbsoluteGaloisGroup K) b :
        Subgroup (AbsoluteGaloisGroup K)) : Set (AbsoluteGaloisGroup K)) :=
      continuousSMul_iff_stabilizer_isOpen.1 inferInstance b
    refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer (AbsoluteGaloisGroup K) a ⊓
        MulAction.stabilizer (AbsoluteGaloisGroup K) b) (fun g hg ↦ ?_) (ha.inter hb)
    rcases hg with ⟨hga, hgb⟩
    change g • (⟨a ⊗ₜ[ℤ] b⟩ : TateTwistTwo K n) = ⟨a ⊗ₜ[ℤ] b⟩
    rw [smul_tmul, MulAction.mem_stabilizer_iff.1 hga, MulAction.mem_stabilizer_iff.1 hgb]
  | add y z ihy ihz =>
    refine Subgroup.isOpen_mono
      (H₁ := MulAction.stabilizer (AbsoluteGaloisGroup K) (⟨y⟩ : TateTwistTwo K n) ⊓
        MulAction.stabilizer (AbsoluteGaloisGroup K) (⟨z⟩ : TateTwistTwo K n))
      (fun g hg ↦ ?_) (ihy.inter ihz)
    rcases hg with ⟨hgy, hgz⟩
    change g • ((⟨y⟩ : TateTwistTwo K n) + ⟨z⟩) = (⟨y⟩ : TateTwistTwo K n) + ⟨z⟩
    rw [smul_add, MulAction.mem_stabilizer_iff.1 hgy, MulAction.mem_stabilizer_iff.1 hgz]

end TateTwistTwo

/-- Canonical universal `G_K`-equivariant pairing `μ_n × μ_n → μ_n^{⊗ 2}`, `(x, y) ↦ x ⊗ₜ y`. -/
@[expose] def tateTwistTwoPairing (K : Type u) [Field K] (n : ℕ) :
    KummerCoeff K n →+ KummerCoeff K n →+ TateTwistTwo K n where
  toFun x :=
    { toFun := fun y ↦ ⟨x ⊗ₜ[ℤ] y⟩
      map_zero' := by ext; exact TensorProduct.tmul_zero _ _
      map_add' := fun y₁ y₂ ↦ by ext; exact TensorProduct.tmul_add _ _ _ }
  map_zero' := by
    ext y
    exact TensorProduct.zero_tmul _ _
  map_add' x₁ x₂ := by
    ext y
    exact TensorProduct.add_tmul _ _ _

/-- Equivariance of `tateTwistTwoPairing`. -/
theorem tateTwistTwoPairing_smul (K : Type u) [Field K] (n : ℕ)
    (g : AbsoluteGaloisGroup K) (x y : KummerCoeff K n) :
    tateTwistTwoPairing K n (g • x) (g • y) = g • tateTwistTwoPairing K n x y :=
  (TateTwistTwo.smul_tmul g x y).symm

/-- **Equivariant Lift from `TateTwistTwo K n`**: every equivariant biadditive pairing
`μ : μ_n × μ_n → P` factors via the equivariant homomorphism
`tateTwistTwoLift μ hμ : μ_n^{⊗ 2} →+[G_K] P`. -/
@[expose] def tateTwistTwoLift {K : Type u} [Field K] {n : ℕ}
    {P : Type*} [AddCommGroup P] [DistribMulAction (AbsoluteGaloisGroup K) P]
    (μ : KummerCoeff K n →+ KummerCoeff K n →+ P)
    (hμ : ∀ (g : AbsoluteGaloisGroup K) (x y : KummerCoeff K n),
      μ (g • x) (g • y) = g • μ x y) :
    TateTwistTwo K n →+[AbsoluteGaloisGroup K] P :=
  let bil : KummerCoeff K n →ₗ[ℤ] KummerCoeff K n →ₗ[ℤ] P :=
    LinearMap.mk₂ ℤ (fun x y ↦ μ x y)
      (fun x₁ x₂ y ↦ by simp)
      (fun r x y ↦ by simp)
      (fun x y₁ y₂ ↦ by simp)
      (fun r x y ↦ by simp)
  let liftL : TensorProduct ℤ (KummerCoeff K n) (KummerCoeff K n) →ₗ[ℤ] P :=
    TensorProduct.lift bil
  { toFun := fun t ↦ liftL t.val
    map_zero' := map_zero liftL
    map_add' := fun x y ↦ map_add liftL x.val y.val
    map_smul' := fun g t ↦ by
      rcases t with ⟨t⟩
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        change liftL (g • (⟨a ⊗ₜ[ℤ] b⟩ : TateTwistTwo K n)).val = g • liftL (a ⊗ₜ[ℤ] b)
        rw [TateTwistTwo.smul_tmul]
        simp only [liftL, bil]
        exact hμ g a b
      | add y z ihy ihz =>
        change liftL (g • ((⟨y⟩ : TateTwistTwo K n) + ⟨z⟩)).val = g • liftL (y + z)
        rw [smul_add, TateTwistTwo.add_val, map_add, map_add, smul_add]
        exact congrArg₂ (· + ·) ihy ihz }

/-- Evaluation of `tateTwistTwoLift μ hμ` on a pure tensor `tateTwistTwoPairing K n x y`. -/
@[simp]
theorem tateTwistTwoLift_pairing {K : Type u} [Field K] {n : ℕ}
    {P : Type*} [AddCommGroup P] [DistribMulAction (AbsoluteGaloisGroup K) P]
    (μ : KummerCoeff K n →+ KummerCoeff K n →+ P)
    (hμ : ∀ (g : AbsoluteGaloisGroup K) (x y : KummerCoeff K n),
      μ (g • x) (g • y) = g • μ x y)
    (x y : KummerCoeff K n) :
    tateTwistTwoLift μ hμ (tateTwistTwoPairing K n x y) = μ x y := by
  dsimp only [tateTwistTwoLift, tateTwistTwoPairing]
  change (TensorProduct.lift (LinearMap.mk₂ ℤ (fun a b ↦ μ a b)
    (fun x₁ x₂ y ↦ by simp) (fun r x y ↦ by simp)
    (fun x y₁ y₂ ↦ by simp) (fun r x y ↦ by simp))) (x ⊗ₜ[ℤ] y) = μ x y
  rw [TensorProduct.lift.tmul]
  rfl

/-- **Canonical Level-Change Transition Map `μ_n^{⊗ 2} →+[G_K] μ_m^{⊗ 2}`** for `m ∣ n`,
induced by `kummerCoeffPow K h ⊗ kummerCoeffPow K h`. -/
@[expose] def tateTwistTwoPow (K : Type u) [Field K] {m n : ℕ} (h : m ∣ n) :
    TateTwistTwo K n →+[AbsoluteGaloisGroup K] TateTwistTwo K m :=
  tateTwistTwoLift
    { toFun := fun x ↦
        { toFun := fun y ↦ tateTwistTwoPairing K m (kummerCoeffPow K h x) (kummerCoeffPow K h y)
          map_zero' := by rw [map_zero, map_zero]
          map_add' := fun y₁ y₂ ↦ by rw [map_add, map_add] }
      map_zero' := AddMonoidHom.ext fun y ↦ by
        change tateTwistTwoPairing K m (kummerCoeffPow K h 0) (kummerCoeffPow K h y) = 0
        rw [map_zero, map_zero, AddMonoidHom.zero_apply]
      map_add' := fun x₁ x₂ ↦ AddMonoidHom.ext fun y ↦ by
        change tateTwistTwoPairing K m (kummerCoeffPow K h (x₁ + x₂)) (kummerCoeffPow K h y) = _
        rw [map_add, map_add, AddMonoidHom.add_apply]
        rfl }
    (fun g x y ↦ by
      have hgx : kummerCoeffPow K h (g • x) = g • kummerCoeffPow K h x :=
        (kummerCoeffPow K h).map_smul' g x
      have hgy : kummerCoeffPow K h (g • y) = g • kummerCoeffPow K h y :=
        (kummerCoeffPow K h).map_smul' g y
      change tateTwistTwoPairing K m (kummerCoeffPow K h (g • x)) (kummerCoeffPow K h (g • y)) =
        g • tateTwistTwoPairing K m (kummerCoeffPow K h x) (kummerCoeffPow K h y)
      rw [hgx, hgy, tateTwistTwoPairing_smul])

/-- Action of `tateTwistTwoPow` on pure tensors. -/
@[simp]
theorem tateTwistTwoPow_pairing (K : Type u) [Field K] {m n : ℕ} (h : m ∣ n)
    (x y : KummerCoeff K n) :
    tateTwistTwoPow K h (tateTwistTwoPairing K n x y) =
      tateTwistTwoPairing K m (kummerCoeffPow K h x) (kummerCoeffPow K h y) :=
  tateTwistTwoLift_pairing _ _ x y

/-- **Base-Change Map on Tate Twists `μ_n(K^s)^{⊗ 2} →+ μ_n(L^s)^{⊗ 2}`** induced by an embedding
`τ : SeparableClosure K →ₐ[K] SeparableClosure L`. -/
@[expose] def tateTwistTwoBaseChange {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    (n : ℕ) (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    TateTwistTwo K n →+ TateTwistTwo L n :=
  let mapL : TensorProduct ℤ (KummerCoeff K n) (KummerCoeff K n) →ₗ[ℤ]
      TensorProduct ℤ (KummerCoeff L n) (KummerCoeff L n) :=
    TensorProduct.map (kummerCoeffBaseChange n τ).toIntLinearMap
      (kummerCoeffBaseChange n τ).toIntLinearMap
  { toFun := fun t ↦ ⟨mapL t.val⟩
    map_zero' := by ext; exact map_zero mapL
    map_add' := fun x y ↦ by ext; exact map_add mapL x.val y.val }

/-- Action of `tateTwistTwoBaseChange` on pure tensors. -/
@[simp]
theorem tateTwistTwoBaseChange_pairing {K : Type u} [Field K] {L : Type v} [Field L]
    [Algebra K L] (n : ℕ) (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (x y : KummerCoeff K n) :
    tateTwistTwoBaseChange n τ (tateTwistTwoPairing K n x y) =
      tateTwistTwoPairing L n (kummerCoeffBaseChange n τ x) (kummerCoeffBaseChange n τ y) := by
  ext
  exact TensorProduct.map_tmul _ _ x y

/-- Equivariance of `tateTwistTwoBaseChange` along `absoluteGaloisGroupMap τ`. -/
theorem tateTwistTwoBaseChange_smul {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    (n : ℕ) (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (g : AbsoluteGaloisGroup L) (t : TateTwistTwo K n) :
    tateTwistTwoBaseChange n τ (absoluteGaloisGroupMap τ g • t) =
      g • tateTwistTwoBaseChange n τ t := by
  rcases t with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TateTwistTwo.smul_tmul]
    change tateTwistTwoBaseChange n τ
        (tateTwistTwoPairing K n (absoluteGaloisGroupMap τ g • a)
          (absoluteGaloisGroupMap τ g • b)) =
      g • tateTwistTwoBaseChange n τ (tateTwistTwoPairing K n a b)
    rw [tateTwistTwoBaseChange_pairing, tateTwistTwoBaseChange_pairing,
      kummerCoeffBaseChange_smul, kummerCoeffBaseChange_smul, tateTwistTwoPairing_smul]
  | add y z ihy ihz =>
    change tateTwistTwoBaseChange n τ
        (absoluteGaloisGroupMap τ g • ((⟨y⟩ : TateTwistTwo K n) + ⟨z⟩)) =
      g • tateTwistTwoBaseChange n τ ((⟨y⟩ : TateTwistTwo K n) + ⟨z⟩)
    rw [smul_add, map_add, map_add, smul_add, ihy, ihz]

/-- **Canonical Mod-$n$ Galois–Chern Symbol Map**
$c_{2, K, n} : K_2^{\mathrm{M}}(K) \to H^2(G_K, \mu_n^{\otimes 2})$. -/
@[expose] def galoisChernTateTwist (K : Type u) [Field K] (n : ℕ) (hn : IsUnit (n : K)) :
    MilnorKGroup K 2 →+ H2 (AbsoluteGaloisGroup K) (TateTwistTwo K n) :=
  galoisChernSymbol K n hn (TateTwistTwo K n) (tateTwistTwoPairing K n)
    (tateTwistTwoPairing_smul K n)

/-- Every general `galoisChernSymbol` factors canonically through `galoisChernTateTwist` via
`tateTwistTwoLift`. -/
theorem explicitCoeff2_tateTwistTwoLift_galoisChernTateTwist (K : Type u) [Field K]
    (n : ℕ) (hn : IsUnit (n : K))
    {P : Type*} [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    [DistribMulAction (AbsoluteGaloisGroup K) P] [ContinuousSMul (AbsoluteGaloisGroup K) P]
    (μ : KummerCoeff K n →+ KummerCoeff K n →+ P)
    (hμ : ∀ (g : AbsoluteGaloisGroup K) (x y : KummerCoeff K n),
      μ (g • x) (g • y) = g • μ x y)
    (z : MilnorKGroup K 2) :
    explicitCoeff2 (AbsoluteGaloisGroup K) (TateTwistTwo K n) (tateTwistTwoLift μ hμ)
        continuous_of_discreteTopology (galoisChernTateTwist K n hn z) =
      galoisChernSymbol K n hn P μ hμ z :=
  explicitCoeff2_galoisChernSymbol K n hn (tateTwistTwoPairing K n) (tateTwistTwoPairing_smul K n)
    μ hμ (tateTwistTwoLift μ hμ) (tateTwistTwoLift_pairing μ hμ) z

/-- **Projective Level-Change Compatibility for `galoisChernTateTwist`**:
for `m ∣ n`, pushing `galoisChernTateTwist K n` forward along `tateTwistTwoPow K h` equals
`galoisChernTateTwist K m`. -/
theorem explicitCoeff2_tateTwistTwoPow_galoisChernTateTwist (K : Type u) [Field K]
    {m n : ℕ} (h : m ∣ n) (hn : IsUnit (n : K)) (z : MilnorKGroup K 2) :
    explicitCoeff2 (AbsoluteGaloisGroup K) (TateTwistTwo K n) (tateTwistTwoPow K h)
        continuous_of_discreteTopology (galoisChernTateTwist K n hn z) =
      galoisChernTateTwist K m (isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hn) z :=
  explicitCoeff2_galoisChernSymbol_levelChange K h hn (tateTwistTwoPairing K n)
    (tateTwistTwoPairing_smul K n) (tateTwistTwoPairing K m) (tateTwistTwoPairing_smul K m)
    (tateTwistTwoPow K h) (tateTwistTwoPow_pairing K h) z

/-- **Base-Change Functoriality for `galoisChernTateTwist`** along any field extension `K → L`
with separable-closure embedding `τ : SeparableClosure K →ₐ[K] SeparableClosure L`. -/
theorem explicitMap2_galoisChernTateTwist {K : Type u} [Field K] {L : Type v} [Field L]
    [Algebra K L] (n : ℕ) (hn : IsUnit (n : K))
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (z : MilnorKGroup K 2) :
    explicitMap2 (AbsoluteGaloisGroup K) (TateTwistTwo K n) (AbsoluteGaloisGroup L)
        (TateTwistTwo L n) (absoluteGaloisGroupMap τ) (tateTwistTwoBaseChange n τ)
        continuous_of_discreteTopology (tateTwistTwoBaseChange_smul n τ)
        (galoisChernTateTwist K n hn z) =
      galoisChernTateTwist L n (by simpa using hn.map (algebraMap K L))
        (MilnorKGroup.map 2 (algebraMap K L) z) :=
  explicitMap2_galoisChernSymbol n hn τ (tateTwistTwoPairing K n) (tateTwistTwoPairing_smul K n)
    (tateTwistTwoPairing L n) (tateTwistTwoPairing_smul L n) (tateTwistTwoBaseChange n τ)
    (tateTwistTwoBaseChange_smul n τ) (tateTwistTwoBaseChange_pairing n τ) z

/-- **The $p$-Adic Projective Galois Cohomology Group**
$\varprojlim_r H^2(G_K, \mu_{p^r}^{\otimes 2})$ as the additive subgroup of compatible families in
`∀ r : ℕ, H2 (AbsoluteGaloisGroup K) (TateTwistTwo K (p ^ r))`. -/
@[expose] def padicH2TateTwistTwoSubgroup (K : Type u) [Field K] (p : ℕ) :
    AddSubgroup (∀ r : ℕ, H2 (AbsoluteGaloisGroup K) (TateTwistTwo K (p ^ r))) where
  carrier := {c | ∀ r : ℕ,
    explicitCoeff2 (AbsoluteGaloisGroup K) (TateTwistTwo K (p ^ (r + 1)))
      (tateTwistTwoPow K (pow_dvd_pow p (Nat.le_succ r)))
      continuous_of_discreteTopology (c (r + 1)) = c r}
  zero_mem' r :=
    (explicitCoeff2 (AbsoluteGaloisGroup K) (TateTwistTwo K (p ^ (r + 1)))
      (tateTwistTwoPow K (pow_dvd_pow p (Nat.le_succ r)))
      continuous_of_discreteTopology).map_zero'
  add_mem' ha hb r :=
    ((explicitCoeff2 (AbsoluteGaloisGroup K) (TateTwistTwo K (p ^ (r + 1)))
      (tateTwistTwoPow K (pow_dvd_pow p (Nat.le_succ r)))
      continuous_of_discreteTopology).map_add' _ _).trans (congrArg₂ (· + ·) (ha r) (hb r))
  neg_mem' {a} ha r := by
    let f := explicitCoeff2 (AbsoluteGaloisGroup K) (TateTwistTwo K (p ^ (r + 1)))
      (tateTwistTwoPow K (pow_dvd_pow p (Nat.le_succ r))) continuous_of_discreteTopology
    have h0 : f (-(a (r + 1))) + f (a (r + 1)) = 0 :=
      (f.map_add' _ _).symm.trans (by rw [neg_add_cancel]; exact f.map_zero')
    rw [ha r] at h0
    exact eq_neg_of_add_eq_zero_left h0

/-- Type abbreviation for the projective limit $\varprojlim_r H^2(G_K, \mu_{p^r}^{\otimes 2})$. -/
abbrev PadicH2TateTwistTwo (K : Type u) [Field K] (p : ℕ) : Type u :=
  padicH2TateTwistTwoSubgroup K p

/-- **Canonical $p$-Adic Galois–Chern Symbol Homomorphism**
$c_{2, K, p^\infty} : K_2^{\mathrm{M}}(K) \to \varprojlim_r H^2(G_K, \mu_{p^r}^{\otimes 2})$
for any field `K` and integer `p` invertible in `K` (e.g. any prime `p ≠ char(K)`). -/
@[expose] def galoisChernPadic (K : Type u) [Field K] (p : ℕ) (hp : IsUnit (p : K)) :
    MilnorKGroup K 2 →+ PadicH2TateTwistTwo K p where
  toFun z :=
    ⟨fun r ↦ galoisChernTateTwist K (p ^ r) (by simpa using hp.pow r) z, fun r ↦ by
      simpa using explicitCoeff2_tateTwistTwoPow_galoisChernTateTwist K
        (pow_dvd_pow p (Nat.le_succ r)) (by simpa using hp.pow (r + 1)) z⟩
  map_zero' := by
    ext r
    exact (galoisChernTateTwist K (p ^ r) (by simpa using hp.pow r)).map_zero'
  map_add' x y := by
    ext r
    exact (galoisChernTateTwist K (p ^ r) (by simpa using hp.pow r)).map_add' x y

/-- Level-$r$ component formula for `galoisChernPadic`. -/
@[simp]
theorem galoisChernPadic_apply_level (K : Type u) [Field K] (p : ℕ) (hp : IsUnit (p : K))
    (z : MilnorKGroup K 2) (r : ℕ) :
    (galoisChernPadic K p hp z).1 r =
      galoisChernTateTwist K (p ^ r) (by simpa using hp.pow r) z :=
  rfl

/-- **Level-wise Base-Change Functoriality for `galoisChernPadic`**:
at every level `r`, pulling back `galoisChernPadic K p hp z` along `τ : K^s →ₐ[K] L^s` equals
`galoisChernPadic L p hpL (MilnorKGroup.map 2 (algebraMap K L) z)` at level `r`. -/
theorem galoisChernPadic_baseChange {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    (p : ℕ) (hp : IsUnit (p : K)) (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (z : MilnorKGroup K 2) (r : ℕ) :
    explicitMap2 (AbsoluteGaloisGroup K) (TateTwistTwo K (p ^ r)) (AbsoluteGaloisGroup L)
        (TateTwistTwo L (p ^ r)) (absoluteGaloisGroupMap τ) (tateTwistTwoBaseChange (p ^ r) τ)
        continuous_of_discreteTopology (tateTwistTwoBaseChange_smul (p ^ r) τ)
        ((galoisChernPadic K p hp z).1 r) =
      (galoisChernPadic L p (by simpa using hp.map (algebraMap K L))
        (MilnorKGroup.map 2 (algebraMap K L) z)).1 r := by
  simpa only [galoisChernPadic_apply_level] using
    explicitMap2_galoisChernTateTwist (p ^ r) (by simpa using hp.pow r) τ z

end TateTwistAndPadicLimit

/-! ### 3. Beilinson–Kato Galois/Étale Chern Classes on $K(Y_1(L))$ -/

section BeilinsonKatoChernClasses

/-- Any nonzero natural number is invertible in `Y1FunctionField K L` when `K` embeds into `ℂ`. -/
theorem isUnit_natCast_y1FunctionField {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (n : ℕ) [NeZero n] :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    IsUnit (n : Y1FunctionField K L) := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  have hnK : IsUnit (n : K) := isUnit_natCast_of_ringHom_complex φ n
  simpa only [map_natCast] using
    hnK.map ((algebraMap (Y1CoordRing K L) (Y1FunctionField K L)).comp
      (algebraMap K (Y1CoordRing K L)))

/-- **Mod-$n$ Beilinson–Kato Galois–Chern Class** in
$H^2(G_{K(Y_1(L))}, \mu_n^{\otimes 2})$ attached to `beilinsonKatoZetaField`. -/
@[expose] def beilinsonKatoChernModN {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (n : ℕ) [NeZero n] (c d : ℕ) (hc : Nat.Coprime c (6 * L))
    (hd : Nat.Coprime d (6 * L)) (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    H2 (AbsoluteGaloisGroup (Y1FunctionField K L)) (TateTwistTwo (Y1FunctionField K L) n) :=
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  galoisChernTateTwist (Y1FunctionField K L) n (isUnit_natCast_y1FunctionField φ L h4 n)
    (beilinsonKatoZetaField φ L h4 c d hc hd a b ha hb)

/-- Exact level-change compatibility (`m ∣ n`) of `beilinsonKatoChernModN`. -/
theorem beilinsonKatoChernModN_levelChange {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
    (c d : ℕ) (hc : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    explicitCoeff2 (AbsoluteGaloisGroup (Y1FunctionField K L))
        (TateTwistTwo (Y1FunctionField K L) n)
        (tateTwistTwoPow (Y1FunctionField K L) h)
        continuous_of_discreteTopology
        (beilinsonKatoChernModN φ L h4 n c d hc hd a b ha hb) =
      beilinsonKatoChernModN φ L h4 m c d hc hd a b ha hb := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  exact explicitCoeff2_tateTwistTwoPow_galoisChernTateTwist (Y1FunctionField K L) h
    (isUnit_natCast_y1FunctionField φ L h4 n)
    (beilinsonKatoZetaField φ L h4 c d hc hd a b ha hb)

/-- **$p$-Adic Projective Beilinson–Kato Galois–Chern Class** in
$\varprojlim_r H^2(G_{K(Y_1(L))}, \mu_{p^r}^{\otimes 2})$ attached to `beilinsonKatoZetaField`. -/
@[expose] def beilinsonKatoChernPadic {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (p : ℕ) [NeZero p] (c d : ℕ) (hc : Nat.Coprime c (6 * L))
    (hd : Nat.Coprime d (6 * L)) (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    PadicH2TateTwistTwo (Y1FunctionField K L) p :=
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  galoisChernPadic (Y1FunctionField K L) p (isUnit_natCast_y1FunctionField φ L h4 p)
    (beilinsonKatoZetaField φ L h4 c d hc hd a b ha hb)

/-- Exact skew-symmetry of the $p$-adic Beilinson–Kato Chern class:
`c_{L, c, d}(a, b) = -c_{L, d, c}(b, a)`. -/
theorem beilinsonKatoChernPadic_skew {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (p : ℕ) [NeZero p] (c d : ℕ) (hc : Nat.Coprime c (6 * L))
    (hd : Nat.Coprime d (6 * L)) (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    beilinsonKatoChernPadic φ L h4 p c d hc hd a b ha hb =
      -beilinsonKatoChernPadic φ L h4 p d c hd hc b a hb ha := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  simp only [beilinsonKatoChernPadic]
  rw [beilinsonKatoZetaField_skew φ L h4 c d hc hd a b ha hb, map_neg]

/-- Diagonal $2$-torsion of the $p$-adic Beilinson–Kato Chern class:
`2 • c_{L, c, c}(a, a) = 0`. -/
theorem beilinsonKatoChernPadic_diag_two_torsion {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4 : 4 ≤ L) (p : ℕ) [NeZero p] (c : ℕ) (hc : Nat.Coprime c (6 * L))
    (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    2 • beilinsonKatoChernPadic φ L h4 p c c hc hc a a ha ha = 0 := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  simp only [beilinsonKatoChernPadic]
  rw [← map_nsmul, beilinsonKatoZetaField_diag_two_torsion φ L h4 c hc a ha, map_zero]

/-- Left evenness of the $p$-adic Beilinson–Kato Chern class:
`c_{L, c, d}(-a, b) = c_{L, c, d}(a, b)`. -/
theorem beilinsonKatoChernPadic_neg_left {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (p : ℕ) [NeZero p] (c d : ℕ) (hc : Nat.Coprime c (6 * L))
    (hd : Nat.Coprime d (6 * L)) (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    beilinsonKatoChernPadic φ L h4 p c d hc hd (-a) b (fun h ↦ ha (dvd_neg.mp h)) hb =
      beilinsonKatoChernPadic φ L h4 p c d hc hd a b ha hb := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  simp only [beilinsonKatoChernPadic, beilinsonKatoZetaField_def]
  rw [beilinsonKatoZeta_neg_left]

/-- Right evenness of the $p$-adic Beilinson–Kato Chern class:
`c_{L, c, d}(a, -b) = c_{L, c, d}(a, b)`. -/
theorem beilinsonKatoChernPadic_neg_right {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (p : ℕ) [NeZero p] (c d : ℕ) (hc : Nat.Coprime c (6 * L))
    (hd : Nat.Coprime d (6 * L)) (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    beilinsonKatoChernPadic φ L h4 p c d hc hd a (-b) ha (fun h ↦ hb (dvd_neg.mp h)) =
      beilinsonKatoChernPadic φ L h4 p c d hc hd a b ha hb := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  simp only [beilinsonKatoChernPadic, beilinsonKatoZetaField_def]
  rw [beilinsonKatoZeta_neg_right]

/-- Left mod-$L$ periodicity of the $p$-adic Beilinson–Kato Chern class:
`c_{L, c, d}(a + k L, b) = c_{L, c, d}(a, b)`. -/
theorem beilinsonKatoChernPadic_add_mul_left {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (p : ℕ) [NeZero p] (c d : ℕ) (hc : Nat.Coprime c (6 * L))
    (hd : Nat.Coprime d (6 * L)) (a b k : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b))
    (ha' : ¬((L : ℤ) ∣ a + k * (L : ℤ))) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    beilinsonKatoChernPadic φ L h4 p c d hc hd (a + k * (L : ℤ)) b ha' hb =
      beilinsonKatoChernPadic φ L h4 p c d hc hd a b ha hb := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  simp only [beilinsonKatoChernPadic, beilinsonKatoZetaField_def]
  rw [beilinsonKatoZeta_add_mul_left]

/-- Right mod-$L$ periodicity of the $p$-adic Beilinson–Kato Chern class:
`c_{L, c, d}(a, b + k L) = c_{L, c, d}(a, b)`. -/
theorem beilinsonKatoChernPadic_add_mul_right {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (p : ℕ) [NeZero p] (c d : ℕ) (hc : Nat.Coprime c (6 * L))
    (hd : Nat.Coprime d (6 * L)) (a b k : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b))
    (hb' : ¬((L : ℤ) ∣ b + k * (L : ℤ))) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    beilinsonKatoChernPadic φ L h4 p c d hc hd a (b + k * (L : ℤ)) ha hb' =
      beilinsonKatoChernPadic φ L h4 p c d hc hd a b ha hb := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  simp only [beilinsonKatoChernPadic, beilinsonKatoZetaField_def]
  rw [beilinsonKatoZeta_add_mul_right]

/-- **Kato's Left $(c_1, c_2)$-Smoothing Compatibility in $\varprojlim_r H^2(G_{K(Y_1(L))},
\mu_{p^r}^{\otimes 2})$** (*Astérisque* **295**, §8.4):
`c₂² • c(c₁, d; a, b) - c(c₁, d; c₂ a, b) = c₁² • c(c₂, d; a, b) - c(c₂, d; c₁ a, b)`. -/
theorem beilinsonKatoChernPadic_smoothing_left {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4 : 4 ≤ L) (p : ℕ) [NeZero p] (c₁ c₂ d : ℕ)
    (hc₁ : Nat.Coprime c₁ (6 * L)) (hc₂ : Nat.Coprime c₂ (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    c₂ ^ 2 • beilinsonKatoChernPadic φ L h4 p c₁ d hc₁ hd a b ha hb -
        beilinsonKatoChernPadic φ L h4 p c₁ d hc₁ hd ((c₂ : ℤ) * a) b
          (not_dvd_mul_of_coprime hc₂ ha) hb =
      c₁ ^ 2 • beilinsonKatoChernPadic φ L h4 p c₂ d hc₂ hd a b ha hb -
        beilinsonKatoChernPadic φ L h4 p c₂ d hc₂ hd ((c₁ : ℤ) * a) b
          (not_dvd_mul_of_coprime hc₁ ha) hb := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  let ch : MilnorKGroup (Y1CoordRing K L) 2 →+ PadicH2TateTwistTwo (Y1FunctionField K L) p :=
    (galoisChernPadic (Y1FunctionField K L) p (isUnit_natCast_y1FunctionField φ L h4 p)).comp
      (MilnorKGroup.map 2 (algebraMap (Y1CoordRing K L) (Y1FunctionField K L)))
  have hLK := isUnit_natCast_of_ringHom_complex φ L
  have hsm := congrArg ch
    (beilinsonKatoZeta_smoothing_left K L h4 hLK hc₁ hc₂ hd a b ha hb)
  simp only [map_sub, map_nsmul] at hsm
  exact hsm

/-- **Kato's Right $(d_1, d_2)$-Smoothing Compatibility in $\varprojlim_r H^2(G_{K(Y_1(L))},
\mu_{p^r}^{\otimes 2})$** (*Astérisque* **295**, §8.4):
`d₂² • c(c, d₁; a, b) - c(c, d₁; a, d₂ b) = d₁² • c(c, d₂; a, b) - c(c, d₂; a, d₁ b)`. -/
theorem beilinsonKatoChernPadic_smoothing_right {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4 : 4 ≤ L) (p : ℕ) [NeZero p] (c d₁ d₂ : ℕ)
    (hc : Nat.Coprime c (6 * L)) (hd₁ : Nat.Coprime d₁ (6 * L)) (hd₂ : Nat.Coprime d₂ (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    d₂ ^ 2 • beilinsonKatoChernPadic φ L h4 p c d₁ hc hd₁ a b ha hb -
        beilinsonKatoChernPadic φ L h4 p c d₁ hc hd₁ a ((d₂ : ℤ) * b) ha
          (not_dvd_mul_of_coprime hd₂ hb) =
      d₁ ^ 2 • beilinsonKatoChernPadic φ L h4 p c d₂ hc hd₂ a b ha hb -
        beilinsonKatoChernPadic φ L h4 p c d₂ hc hd₂ a ((d₁ : ℤ) * b) ha
          (not_dvd_mul_of_coprime hd₁ hb) := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  let ch : MilnorKGroup (Y1CoordRing K L) 2 →+ PadicH2TateTwistTwo (Y1FunctionField K L) p :=
    (galoisChernPadic (Y1FunctionField K L) p (isUnit_natCast_y1FunctionField φ L h4 p)).comp
      (MilnorKGroup.map 2 (algebraMap (Y1CoordRing K L) (Y1FunctionField K L)))
  have hLK := isUnit_natCast_of_ringHom_complex φ L
  have hsm := congrArg ch
    (beilinsonKatoZeta_smoothing_right K L h4 hLK hc hd₁ hd₂ a b ha hb)
  simp only [map_sub, map_nsmul] at hsm
  exact hsm

/-- The diamond automorphism `⟨u⟩^*` induced on the modular function field `Y1FunctionField K L`. -/
@[expose] def y1FunctionFieldDiamondAut {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (u : (ZMod L)ˣ) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    Y1FunctionField K L ≃+* Y1FunctionField K L :=
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  IsFractionRing.ringEquivOfRingEquiv (y1CoordRingDiamondAut K L h4 u).toRingEquiv

/-- **Exact Diamond Equivariance of `beilinsonKatoZetaField` on `K(Y₁(L))`**:
`⟨u⟩_* z_{L, c, d}(a, b) = z_{L, c, d}(u a, u b)` in $K_2^{\mathrm{M}}(K(Y_1(L)))$. -/
theorem beilinsonKatoZetaField_diamond_pullback {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4 : 4 ≤ L) (u : (ZMod L)ˣ) (c d : ℕ)
    (hc : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    have hau : ¬((L : ℤ) ∣ (u.val.val : ℤ) * a) := by
      have hu_unit : IsUnit ((u.val.val : ℕ) : ZMod L) := by simp
      have hcop : IsCoprime (L : ℤ) (u.val.val : ℤ) :=
        (Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime u.val.val L).mp hu_unit)).symm
      exact fun hdvd ↦ ha (hcop.dvd_of_dvd_mul_left hdvd)
    have hbu : ¬((L : ℤ) ∣ (u.val.val : ℤ) * b) := by
      have hu_unit : IsUnit ((u.val.val : ℕ) : ZMod L) := by simp
      have hcop : IsCoprime (L : ℤ) (u.val.val : ℤ) :=
        (Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime u.val.val L).mp hu_unit)).symm
      exact fun hdvd ↦ hb (hcop.dvd_of_dvd_mul_left hdvd)
    MilnorKGroup.map 2 (y1FunctionFieldDiamondAut φ L h4 u).toRingHom
        (beilinsonKatoZetaField φ L h4 c d hc hd a b ha hb) =
      beilinsonKatoZetaField φ L h4 c d hc hd ((u.val.val : ℤ) * a) ((u.val.val : ℤ) * b)
        hau hbu := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  intro _hau hbu
  simp only [beilinsonKatoZetaField_def]
  have hcomm :
      ((y1FunctionFieldDiamondAut φ L h4 u).toRingHom).comp
          (algebraMap (Y1CoordRing K L) (Y1FunctionField K L)) =
        (algebraMap (Y1CoordRing K L) (Y1FunctionField K L)).comp
          (y1CoordRingDiamondAut K L h4 u).toRingHom := by
    ext x
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap
      (y1CoordRingDiamondAut K L h4 u).toRingEquiv x
  rw [← AddMonoidHom.comp_apply, ← MilnorKGroup.map_comp, hcomm, MilnorKGroup.map_comp,
    AddMonoidHom.comp_apply, beilinsonKatoZeta_diamond_pullback]

/-- **Base-Change Functoriality of the $p$-Adic Beilinson–Kato Chern Class** along any field
extension `Y1FunctionField K L → F` with `τ : SeparableClosure (Y1FunctionField K L) →ₐ[...]
SeparableClosure F`. -/
theorem beilinsonKatoChernPadic_baseChange {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (p : ℕ) [NeZero p] (c d : ℕ) (hc : Nat.Coprime c (6 * L))
    (hd : Nat.Coprime d (6 * L)) (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b))
    {F : Type v} [Field F] :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    ∀ [Algebra (Y1FunctionField K L) F]
      (τ : SeparableClosure (Y1FunctionField K L) →ₐ[Y1FunctionField K L] SeparableClosure F)
      (r : ℕ),
      explicitMap2 (AbsoluteGaloisGroup (Y1FunctionField K L))
          (TateTwistTwo (Y1FunctionField K L) (p ^ r))
          (AbsoluteGaloisGroup F) (TateTwistTwo F (p ^ r))
          (absoluteGaloisGroupMap τ) (tateTwistTwoBaseChange (p ^ r) τ)
          continuous_of_discreteTopology (tateTwistTwoBaseChange_smul (p ^ r) τ)
          ((beilinsonKatoChernPadic φ L h4 p c d hc hd a b ha hb).1 r) =
        (galoisChernPadic F p
          (by
            simpa using (isUnit_natCast_y1FunctionField φ L h4 p).map
              (algebraMap (Y1FunctionField K L) F))
          (MilnorKGroup.map 2 (algebraMap (Y1FunctionField K L) F)
            (beilinsonKatoZetaField φ L h4 c d hc hd a b ha hb))).1 r := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  dsimp only
  intro _ τ r
  exact galoisChernPadic_baseChange p (isUnit_natCast_y1FunctionField φ L h4 p) τ
    (beilinsonKatoZetaField φ L h4 c d hc hd a b ha hb) r

/-- **Diamond Compatibility of `beilinsonKatoChernPadic`**: applying `galoisChernPadic` to the
diamond-pushed symbol `⟨u⟩_* z_{L, c, d}(a, b)` yields `beilinsonKatoChernPadic` at `(u a, u b)`. -/
theorem beilinsonKatoChernPadic_diamond_map {K : Type} [Field K] (φ : K →+* ℂ) (L : ℕ)
    [NeZero L] (h4 : 4 ≤ L) (p : ℕ) [NeZero p] (u : (ZMod L)ˣ)
    (c d : ℕ) (hc : Nat.Coprime c (6 * L)) (hd : Nat.Coprime d (6 * L))
    (a b : ℤ) (ha : ¬((L : ℤ) ∣ a)) (hb : ¬((L : ℤ) ∣ b)) :
    let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
    have hau : ¬((L : ℤ) ∣ (u.val.val : ℤ) * a) := by
      have hu_unit : IsUnit ((u.val.val : ℕ) : ZMod L) := by simp
      have hcop : IsCoprime (L : ℤ) (u.val.val : ℤ) :=
        (Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime u.val.val L).mp hu_unit)).symm
      exact fun hdvd ↦ ha (hcop.dvd_of_dvd_mul_left hdvd)
    have hbu : ¬((L : ℤ) ∣ (u.val.val : ℤ) * b) := by
      have hu_unit : IsUnit ((u.val.val : ℕ) : ZMod L) := by simp
      have hcop : IsCoprime (L : ℤ) (u.val.val : ℤ) :=
        (Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime u.val.val L).mp hu_unit)).symm
      exact fun hdvd ↦ hb (hcop.dvd_of_dvd_mul_left hdvd)
    galoisChernPadic (Y1FunctionField K L) p (isUnit_natCast_y1FunctionField φ L h4 p)
        (MilnorKGroup.map 2 (y1FunctionFieldDiamondAut φ L h4 u).toRingHom
          (beilinsonKatoZetaField φ L h4 c d hc hd a b ha hb)) =
      beilinsonKatoChernPadic φ L h4 p c d hc hd
        ((u.val.val : ℤ) * a) ((u.val.val : ℤ) * b) hau hbu := by
  let _ : IsDomain (Y1CoordRing K L) := isDomain_y1CoordRing_of_ringHom_complex φ L h4
  intro hau hbu
  rw [beilinsonKatoZetaField_diamond_pullback φ L h4 u c d hc hd a b ha hb]
  rfl

end BeilinsonKatoChernClasses

/-! ### 4. Comparison with the Mod-$2$ Kummer Cup and Non-Triviality Witnesses -/

section ModTwoComparisonAndWitnesses

attribute [local instance] TopRep.distribMulAction

local instance locallyCompactSpace_absoluteGaloisGroup {F : Type*} [Field F] :
    LocallyCompactSpace (AbsoluteGaloisGroup F) :=
  have : R1Space (AbsoluteGaloisGroup F) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup F) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- The equivariant biadditive pairing `μ₂ × μ₂ → (trivialF2 G_K).V` obtained by transporting
multiplication in `𝔽₂` along `TauCeti.kummerCoeffEquiv K`. -/
@[expose] def mu2ToTrivialF2Pairing (K : Type u) [Field K] [Invertible (2 : K)] :
    KummerCoeff K 2 →+ KummerCoeff K 2 →+ (trivialF2 (AbsoluteGaloisGroup K)).V where
  toFun x :=
    { toFun := fun y ↦
        trivialF2Pairing (AbsoluteGaloisGroup K) (kummerCoeffEquiv K x) (kummerCoeffEquiv K y)
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun y₁ y₂ ↦ by rw [map_add, map_add] }
  map_zero' :=
    AddMonoidHom.ext fun y ↦ by
      change trivialF2Pairing (AbsoluteGaloisGroup K) (kummerCoeffEquiv K 0)
          (kummerCoeffEquiv K y) = 0
      rw [map_zero, map_zero, AddMonoidHom.zero_apply]
  map_add' x₁ x₂ :=
    AddMonoidHom.ext fun y ↦ by
      change trivialF2Pairing (AbsoluteGaloisGroup K) (kummerCoeffEquiv K (x₁ + x₂))
          (kummerCoeffEquiv K y) = _
      rw [map_add, map_add, AddMonoidHom.add_apply]
      rfl

/-- Equivariance of `mu2ToTrivialF2Pairing K`. -/
theorem mu2ToTrivialF2Pairing_smul (K : Type u) [Field K] [Invertible (2 : K)]
    (g : AbsoluteGaloisGroup K) (x y : KummerCoeff K 2) :
    mu2ToTrivialF2Pairing K (g • x) (g • y) = g • mu2ToTrivialF2Pairing K x y := by
  change trivialF2Pairing (AbsoluteGaloisGroup K) (kummerCoeffEquiv K (g • x))
      (kummerCoeffEquiv K (g • y)) =
    g • trivialF2Pairing (AbsoluteGaloisGroup K) (kummerCoeffEquiv K x) (kummerCoeffEquiv K y)
  rw [kummerCoeffEquiv_equivariant, kummerCoeffEquiv_equivariant, trivialF2Pairing_smul_smul]

/-- **Exact Comparison Between the Mod-$2$ Galois–Chern Symbol and `trivialF2TopPairing.cup`**:
for every field `K` with `[Invertible (2 : K)]` and units `u, v ∈ Kˣ`, reading
`galoisChernSymbol K 2 ... (symbol₂ u v)` in canonical continuous cohomology recovers the mod-$2$
Kummer cup `(u) ∪ (v) ∈ H²(G_K, 𝔽₂)`. -/
theorem galoisChernSymbol_mu2_eq_trivialF2Cup (K : Type u) [Field K] [Invertible (2 : K)]
    (u v : Kˣ) :
    let _ : ContinuousSMul (AbsoluteGaloisGroup K) (trivialF2 (AbsoluteGaloisGroup K)).V :=
      (isSmoothDiscrete_trivialF2 (AbsoluteGaloisGroup K)).continuousSMul
    (eqToHom (congrArg (continuousCohomology 2)
        (ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup K)))).hom
      (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
        (trivialF2 (AbsoluteGaloisGroup K)).V
        (galoisChernSymbol K 2 (isUnit_of_invertible (2 : K))
          (trivialF2 (AbsoluteGaloisGroup K)).V
          (mu2ToTrivialF2Pairing K) (mu2ToTrivialF2Pairing_smul K) (symbol₂ u v))) =
      (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (kummerClass u) (kummerClass v) := by
  let _ : ContinuousSMul (AbsoluteGaloisGroup K) (trivialF2 (AbsoluteGaloisGroup K)).V :=
    (isSmoothDiscrete_trivialF2 (AbsoluteGaloisGroup K)).continuousSMul
  dsimp only
  rw [galoisChernSymbol_symbol₂]
  have hpair_eq :
      explicitCup11 (AbsoluteGaloisGroup K) (KummerCoeff K 2) (KummerCoeff K 2)
          (trivialF2 (AbsoluteGaloisGroup K)).V
          (mu2ToTrivialF2Pairing K) continuous_of_discreteTopology (mu2ToTrivialF2Pairing_smul K)
          (kummerMap K 2 (isUnit_of_invertible (2 : K)) u).toAdd
          (kummerMap K 2 (isUnit_of_invertible (2 : K)) v).toAdd =
        explicitCup11 (AbsoluteGaloisGroup K)
          (trivialF2 (AbsoluteGaloisGroup K)).V (trivialF2 (AbsoluteGaloisGroup K)).V
          (trivialF2 (AbsoluteGaloisGroup K)).V
          (trivialF2Pairing (AbsoluteGaloisGroup K)) continuous_of_discreteTopology
          (trivialF2Pairing_smul_smul (AbsoluteGaloisGroup K))
          (explicitCoeff1Equiv (AbsoluteGaloisGroup K) (KummerCoeff K 2) (kummerCoeffEquiv K)
            continuous_of_discreteTopology continuous_of_discreteTopology
            (kummerCoeffEquiv_equivariant K)
            (kummerMap K 2 (isUnit_of_invertible (2 : K)) u).toAdd)
          (explicitCoeff1Equiv (AbsoluteGaloisGroup K) (KummerCoeff K 2) (kummerCoeffEquiv K)
            continuous_of_discreteTopology continuous_of_discreteTopology
            (kummerCoeffEquiv_equivariant K)
            (kummerMap K 2 (isUnit_of_invertible (2 : K)) v).toAdd) := by
    let fK : KummerCoeff K 2 →+[AbsoluteGaloisGroup K] (trivialF2 (AbsoluteGaloisGroup K)).V :=
      { (kummerCoeffEquiv K).toAddMonoidHom with map_smul' := kummerCoeffEquiv_equivariant K }
    have hcup := explicitCoeff2_explicitCup11 (AbsoluteGaloisGroup K)
      (KummerCoeff K 2) (KummerCoeff K 2) (trivialF2 (AbsoluteGaloisGroup K)).V
      (trivialF2 (AbsoluteGaloisGroup K)).V (trivialF2 (AbsoluteGaloisGroup K)).V
      (trivialF2 (AbsoluteGaloisGroup K)).V
      (mu2ToTrivialF2Pairing K) continuous_of_discreteTopology (mu2ToTrivialF2Pairing_smul K)
      (trivialF2Pairing (AbsoluteGaloisGroup K)) continuous_of_discreteTopology
      (trivialF2Pairing_smul_smul (AbsoluteGaloisGroup K))
      fK fK (DistribMulActionHom.id _)
      continuous_of_discreteTopology continuous_of_discreteTopology continuous_of_discreteTopology
      (fun _ _ ↦ rfl)
      (kummerMap K 2 (isUnit_of_invertible (2 : K)) u).toAdd
      (kummerMap K 2 (isUnit_of_invertible (2 : K)) v).toAdd
    have hid2 :
        explicitCoeff2 (AbsoluteGaloisGroup K) (trivialF2 (AbsoluteGaloisGroup K)).V
          (DistribMulActionHom.id _) continuous_of_discreteTopology =
        AddMonoidHom.id _ := by
      ext c
      simp
    rw [hid2, AddMonoidHom.id_apply] at hcup
    rw [explicitCoeff1Equiv_apply, explicitCoeff1Equiv_apply]
    exact hcup
  rw [hpair_eq, ← trivialF2TopPairing_cup_one_one_explicitH1]
  have hk_eq : ∀ w : Kˣ,
      (eqToHom (congrArg (continuousCohomology 1)
          (ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup K)))).hom
        (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup K)
          (trivialF2 (AbsoluteGaloisGroup K)).V
          (explicitCoeff1Equiv (AbsoluteGaloisGroup K) (KummerCoeff K 2) (kummerCoeffEquiv K)
            continuous_of_discreteTopology continuous_of_discreteTopology
            (kummerCoeffEquiv_equivariant K)
            (kummerMap K 2 (isUnit_of_invertible (2 : K)) w).toAdd)) =
      kummerClass w := fun w ↦ by
    rw [← kummerCohomMap_explicitH1 K, ← explicitIso_kummerMap, ← kummerClass_def]
  rw [hk_eq u, hk_eq v]

/-- **Non-Triviality of `galoisChernTateTwist ℝ 2` on `{-1, -1}`**:
`c_{2, ℝ, 2}({-1, -1}) ≠ 0` in $H^2(G_{\mathbb{R}}, \mu_2^{\otimes 2})$. -/
theorem galoisChernTateTwist_real_neg_one_ne_zero :
    galoisChernTateTwist ℝ 2 (isUnit_of_invertible (2 : ℝ)) (symbol₂ (-1 : ℝˣ) (-1 : ℝˣ)) ≠ 0 := by
  let _ : ContinuousSMul (AbsoluteGaloisGroup ℝ) (trivialF2 (AbsoluteGaloisGroup ℝ)).V :=
    (isSmoothDiscrete_trivialF2 (AbsoluteGaloisGroup ℝ)).continuousSMul
  intro h0
  have h1 := congrArg
    (fun c ↦
      (eqToHom (congrArg (continuousCohomology 2)
          (ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup ℝ)))).hom
        (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup ℝ)
          (trivialF2 (AbsoluteGaloisGroup ℝ)).V
          (explicitCoeff2 (AbsoluteGaloisGroup ℝ) (TateTwistTwo ℝ 2)
            (tateTwistTwoLift (mu2ToTrivialF2Pairing ℝ) (mu2ToTrivialF2Pairing_smul ℝ))
            continuous_of_discreteTopology c)))
    h0
  have h0_coeff :
      explicitCoeff2 (AbsoluteGaloisGroup ℝ) (TateTwistTwo ℝ 2)
        (tateTwistTwoLift (mu2ToTrivialF2Pairing ℝ) (mu2ToTrivialF2Pairing_smul ℝ))
        continuous_of_discreteTopology 0 = 0 :=
    (explicitCoeff2 (AbsoluteGaloisGroup ℝ) (TateTwistTwo ℝ 2)
      (tateTwistTwoLift (mu2ToTrivialF2Pairing ℝ) (mu2ToTrivialF2Pairing_smul ℝ))
      continuous_of_discreteTopology).map_zero'
  have h0_equiv :
      explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup ℝ)
        (trivialF2 (AbsoluteGaloisGroup ℝ)).V 0 = 0 :=
    (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup ℝ)
      (trivialF2 (AbsoluteGaloisGroup ℝ)).V).toAddMonoidHom.map_zero'
  rw [explicitCoeff2_tateTwistTwoLift_galoisChernTateTwist,
    galoisChernSymbol_mu2_eq_trivialF2Cup ℝ (-1 : ℝˣ) (-1 : ℝˣ),
    h0_coeff, h0_equiv, map_zero] at h1
  exact cup_kummerClass_neg_one_neg_one_ne_zero_real h1

/-- **Non-Triviality of the $2$-Adic Projective Limit `galoisChernPadic ℝ 2`**:
`c_{2, ℝ, 2^\infty}({-1, -1}) ≠ 0` in $\varprojlim_r H^2(G_{\mathbb{R}}, \mu_{2^r}^{\otimes 2})$. -/
theorem galoisChernPadic_real_two_neg_one_ne_zero :
    galoisChernPadic ℝ 2 (isUnit_of_invertible (2 : ℝ)) (symbol₂ (-1 : ℝˣ) (-1 : ℝˣ)) ≠ 0 := by
  intro h0
  have h1 : (galoisChernPadic ℝ 2 (isUnit_of_invertible (2 : ℝ))
      (symbol₂ (-1 : ℝˣ) (-1 : ℝˣ))).1 1 = 0 := by
    rw [h0]
    rfl
  rw [galoisChernPadic_apply_level] at h1
  have h2 := congrArg (explicitCoeff2 (AbsoluteGaloisGroup ℝ) (TateTwistTwo ℝ (2 ^ 1))
    (tateTwistTwoPow ℝ (show 2 ∣ 2 ^ 1 by norm_num)) continuous_of_discreteTopology) h1
  have h0_map : explicitCoeff2 (AbsoluteGaloisGroup ℝ) (TateTwistTwo ℝ (2 ^ 1))
      (tateTwistTwoPow ℝ (show 2 ∣ 2 ^ 1 by norm_num)) continuous_of_discreteTopology 0 = 0 :=
    (explicitCoeff2 (AbsoluteGaloisGroup ℝ) (TateTwistTwo ℝ (2 ^ 1))
      (tateTwistTwoPow ℝ (show 2 ∣ 2 ^ 1 by norm_num)) continuous_of_discreteTopology).map_zero'
  rw [explicitCoeff2_tateTwistTwoPow_galoisChernTateTwist, h0_map] at h2
  exact galoisChernTateTwist_real_neg_one_ne_zero h2

/-- **Non-Triviality of `galoisChernTateTwist K 2` for Any Real-Embeddable Field `K`**:
for any field `K` admitting a real embedding `[Algebra K ℝ]` with `2 ∈ Kˣ`,
`c_{2, K, 2}({-1, -1}) ≠ 0` in $H^2(G_K, \mu_2^{\otimes 2})$. -/
theorem galoisChernTateTwist_neg_one_ne_zero_of_algebra_real (K : Type u) [Field K]
    [Algebra K ℝ] [Invertible (2 : K)] :
    galoisChernTateTwist K 2 (isUnit_of_invertible (2 : K)) (symbol₂ (-1 : Kˣ) (-1 : Kˣ)) ≠ 0 := by
  intro h0
  let τ : SeparableClosure K →ₐ[K] SeparableClosure ℝ :=
    IsSepClosed.lift (K := K) (L := SeparableClosure K) (M := SeparableClosure ℝ)
  have hbc := explicitMap2_galoisChernTateTwist (K := K) (L := ℝ) 2
    (isUnit_of_invertible (2 : K)) τ (symbol₂ (-1 : Kˣ) (-1 : Kˣ))
  have h0_map : explicitMap2 (AbsoluteGaloisGroup K) (TateTwistTwo K 2)
      (AbsoluteGaloisGroup ℝ) (TateTwistTwo ℝ 2) (absoluteGaloisGroupMap τ)
      (tateTwistTwoBaseChange 2 τ) continuous_of_discreteTopology
      (tateTwistTwoBaseChange_smul 2 τ) 0 = 0 :=
    (explicitMap2 (AbsoluteGaloisGroup K) (TateTwistTwo K 2)
      (AbsoluteGaloisGroup ℝ) (TateTwistTwo ℝ 2) (absoluteGaloisGroupMap τ)
      (tateTwistTwoBaseChange 2 τ) continuous_of_discreteTopology
      (tateTwistTwoBaseChange_smul 2 τ)).map_zero'
  rw [h0, h0_map, MilnorKGroup.map_symbol₂] at hbc
  have hneg : Units.map (algebraMap K ℝ : K →* ℝ) (-1 : Kˣ) = (-1 : ℝˣ) := by
    ext
    simp
  rw [hneg] at hbc
  exact galoisChernTateTwist_real_neg_one_ne_zero hbc.symm

/-- **Non-Triviality of `galoisChernTateTwist ℚ 2` on `{-1, -1}`**:
`c_{2, ℚ, 2}({-1, -1}) ≠ 0` in $H^2(G_{\mathbb{Q}}, \mu_2^{\otimes 2})$, detected by pullback
along the real embedding `ℚ ↪ ℝ`. -/
theorem galoisChernTateTwist_rat_neg_one_ne_zero :
    galoisChernTateTwist ℚ 2 (isUnit_of_invertible (2 : ℚ)) (symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)) ≠ 0 :=
  galoisChernTateTwist_neg_one_ne_zero_of_algebra_real ℚ

/-- **Non-Triviality of the $2$-Adic Projective Limit `galoisChernPadic ℚ 2`**:
`c_{2, ℚ, 2^\infty}({-1, -1}) ≠ 0` in $\varprojlim_r H^2(G_{\mathbb{Q}}, \mu_{2^r}^{\otimes 2})$. -/
theorem galoisChernPadic_rat_two_neg_one_ne_zero :
    galoisChernPadic ℚ 2 (isUnit_of_invertible (2 : ℚ)) (symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)) ≠ 0 := by
  intro h0
  have h1 : (galoisChernPadic ℚ 2 (isUnit_of_invertible (2 : ℚ))
      (symbol₂ (-1 : ℚˣ) (-1 : ℚˣ))).1 1 = 0 := by
    rw [h0]
    rfl
  rw [galoisChernPadic_apply_level] at h1
  have h2 := congrArg (explicitCoeff2 (AbsoluteGaloisGroup ℚ) (TateTwistTwo ℚ (2 ^ 1))
    (tateTwistTwoPow ℚ (show 2 ∣ 2 ^ 1 by norm_num)) continuous_of_discreteTopology) h1
  have h0_map : explicitCoeff2 (AbsoluteGaloisGroup ℚ) (TateTwistTwo ℚ (2 ^ 1))
      (tateTwistTwoPow ℚ (show 2 ∣ 2 ^ 1 by norm_num)) continuous_of_discreteTopology 0 = 0 :=
    (explicitCoeff2 (AbsoluteGaloisGroup ℚ) (TateTwistTwo ℚ (2 ^ 1))
      (tateTwistTwoPow ℚ (show 2 ∣ 2 ^ 1 by norm_num)) continuous_of_discreteTopology).map_zero'
  rw [explicitCoeff2_tateTwistTwoPow_galoisChernTateTwist, h0_map] at h2
  exact galoisChernTateTwist_rat_neg_one_ne_zero h2

end ModTwoComparisonAndWitnesses

end PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

end
