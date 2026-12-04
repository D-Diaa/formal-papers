/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.TwistedGroupoid.TorusSymmetry
public import PaperLib.Analysis.OperatorAlgebraClassification.IntCrossedProduct
public import Mathlib.Topology.Homotopy.Contractible

import PaperLib.Analysis.OperatorAlgebraClassification.PimsnerVoiculescu
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Twisted Transformation Groupoid Bundles and Contractible-Base ELPW Rigidity

Constructs the twisted transformation groupoid $C^*$-algebra
$C^*(\mathbb{Z}^n \times X, \omega_\theta)$ over a compact base $X$ for a continuous alternating
family $\theta : X \to \mathrm{Alt}_n(\mathbb{R})$ as an $n$-fold iterated crossed product over
$C(X, \mathbb{C})$, establishes its universal property and fiber evaluations
$\mathrm{ev}_x : C^*(\mathbb{Z}^n \times X, \omega_\theta) \to^\star_1
C^*_r(\mathbb{Z}^n, \omega_{\theta(x)})$,
and proves ELPW $K_0$-rigidity over arbitrary compact contractible spaces (specializing to compact
intervals $[a, b]$ with the three-way basis transfer `List.TFAE` and to the unit square
$[0, 1] \times [0, 1]$).

## Main declarations

- `CStarAlgebra.twistedBundlePhase`, `CStarAlgebra.TwistedTorusBundle`,
  `CStarAlgebra.TwistedTorusBundle.centerIncl`, `CStarAlgebra.TwistedTorusBundle.gen`,
  `CStarAlgebra.TwistedTorusBundle.weyl`, `CStarAlgebra.TwistedTorusBundle.centerIncl_comm`,
  `CStarAlgebra.TwistedTorusBundle.gen_twist`, `CStarAlgebra.TwistedTorusBundle.existsUnique_lift`,
  `CStarAlgebra.TwistedTorusBundle.eval`, `CStarAlgebra.TwistedTorusBundle.eval_surjective`.
- `CStarAlgebra.elpw_twistedTorusBundle_k0_bijective_of_contractible`,
  `CStarAlgebra.elpw_twistedTorusBundle_Icc_k0_bijective`,
  `CStarAlgebra.elpw_twistedTorusBundle_Icc_basis_tfae`,
  `CStarAlgebra.elpw_twistedTorusBundle_square_k0_bijective`.
-/

public section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology

namespace CStarAlgebra

/-! ### Section 3: Twisted Transformation Groupoid Bundles and ELPW Path-Independence -/

section TwistedTorusBundleSection

/-- Restriction of a family of `(k + 1) × (k + 1)` matrices to the leading `k × k` block. -/
abbrev subThetaX {X : Type*} {k : ℕ}
    (θ : X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : X → Matrix (Fin k) (Fin k) ℝ :=
  fun x i j ↦ θ x i.castSucc j.castSucc

/-- Continuity of the leading `k × k` block `subThetaX θ`. -/
lemma subThetaX_continuous {X : Type*} [TopologicalSpace X] {k : ℕ}
    {θ : X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hθ : Continuous θ) :
    Continuous (subThetaX θ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply j.castSucc).comp ((continuous_apply i.castSucc).comp hθ)

private lemma subThetaX_isAlternating {X : Type*} {k : ℕ}
    {θ : X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (halt : ∀ x, (θ x).IsAlternating) (x : X) :
    (subThetaX θ x).IsAlternating :=
  (halt x).submatrix Fin.castSucc

/-- Continuous phase function $x \mapsto \exp(2\pi i \theta_{jl}(x))$ in $C(X, \mathbb{C})$. -/
@[expose] noncomputable def twistedBundlePhase {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) (j l : Fin n) : C(X, ℂ) :=
  ⟨fun x ↦ Complex.exp (2 * Real.pi * Complex.I * θ x j l),
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_apply l).comp ((continuous_apply j).comp hθ))))⟩

@[simp] theorem twistedBundlePhase_apply {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) (j l : Fin n) (x : X) :
    twistedBundlePhase hθ j l x = Complex.exp (2 * Real.pi * Complex.I * θ x j l) := rfl

theorem twistedBundlePhase_star_mul {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) (j l : Fin n) :
    star (twistedBundlePhase hθ j l) * twistedBundlePhase hθ j l = 1 := by
  ext x; exact star_mul_torusPhase (θ x j l)

theorem twistedBundlePhase_mul_star {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ) (j l : Fin n) :
    twistedBundlePhase hθ j l * star (twistedBundlePhase hθ j l) = 1 := by
  ext x; exact torusPhase_mul_star (θ x j l)

private lemma twistedBundlePhase_diag {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ x, (θ x).IsAlternating) (j : Fin n) :
    twistedBundlePhase hθ j j = 1 := by
  ext x; change Complex.exp (2 * Real.pi * Complex.I * θ x j j) = 1
  rw [(halt x).diag_eq_zero j]; simp

theorem twistedBundlePhase_swap {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ x, (θ x).IsAlternating) (j l : Fin n) :
    twistedBundlePhase hθ l j = star (twistedBundlePhase hθ j l) := by
  ext x
  change Complex.exp (2 * Real.pi * Complex.I * θ x l j) =
    star (Complex.exp (2 * Real.pi * Complex.I * θ x j l))
  rw [(halt x).apply_symm j l, Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg]
  ring

private lemma ofA_comm_of_central_fixed {A : Type*} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
    {c : A} (hcent : ∀ a : A, c * a = a * c) (hfix : α c = c)
    (y : IntCrossedProduct A α) :
    IntCrossedProduct.ofA A α c * y = y * IntCrossedProduct.ofA A α c := by
  have hU : IntCrossedProduct.ofA A α c * IntCrossedProduct.unitaryU A α =
      IntCrossedProduct.unitaryU A α * IntCrossedProduct.ofA A α c := by
    rw [IntCrossedProduct.unitaryU_mul_ofA, hfix]
  have hUstar : IntCrossedProduct.ofA A α c * star (IntCrossedProduct.unitaryU A α) =
      star (IntCrossedProduct.unitaryU A α) * IntCrossedProduct.ofA A α c := by
    calc IntCrossedProduct.ofA A α c * star (IntCrossedProduct.unitaryU A α)
        = (star (IntCrossedProduct.unitaryU A α) * IntCrossedProduct.unitaryU A α) *
            IntCrossedProduct.ofA A α c * star (IntCrossedProduct.unitaryU A α) := by
          rw [IntCrossedProduct.unitaryU_star_mul, one_mul]
      _ = star (IntCrossedProduct.unitaryU A α) *
            (IntCrossedProduct.unitaryU A α * IntCrossedProduct.ofA A α c) *
            star (IntCrossedProduct.unitaryU A α) := by simp only [mul_assoc]
      _ = star (IntCrossedProduct.unitaryU A α) * IntCrossedProduct.ofA A α c *
            (IntCrossedProduct.unitaryU A α * star (IntCrossedProduct.unitaryU A α)) := by
          rw [← hU]; simp only [mul_assoc]
      _ = star (IntCrossedProduct.unitaryU A α) * IntCrossedProduct.ofA A α c := by
          rw [IntCrossedProduct.unitaryU_mul_star, mul_one]
  have hpow : ∀ (u : IntCrossedProduct A α),
      IntCrossedProduct.ofA A α c * u = u * IntCrossedProduct.ofA A α c →
      ∀ m : ℕ, IntCrossedProduct.ofA A α c * u ^ m = u ^ m * IntCrossedProduct.ofA A α c := by
    intro u hu m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hu, ← mul_assoc]
  have hclosed : IsClosed {w : IntCrossedProduct A α |
      IntCrossedProduct.ofA A α c * w = w * IntCrossedProduct.ofA A α c} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  change y ∈ {w | IntCrossedProduct.ofA A α c * w = w * IntCrossedProduct.ofA A α c}
  induction y using UniformSpace.Completion.induction_on with
  | hp => exact hclosed
  | ih f =>
    change IntCrossedProduct.ofA A α c * EnvelopingCStar.of (EnvelopingPre.ofPre f) =
      EnvelopingCStar.of (EnvelopingPre.ofPre f) * IntCrossedProduct.ofA A α c
    rw [CrossedPoly.eq_sum_single (EnvelopingPre.ofPre f), map_sum, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [IntCrossedProduct.of_single]
    have ha : IntCrossedProduct.ofA A α c *
        IntCrossedProduct.ofA A α ((EnvelopingPre.ofPre f).toFinsupp m) =
        IntCrossedProduct.ofA A α ((EnvelopingPre.ofPre f).toFinsupp m) *
          IntCrossedProduct.ofA A α c := by
      rw [← map_mul, ← map_mul, hcent]
    split_ifs
    · rw [← mul_assoc, ha, mul_assoc, hpow _ hU, ← mul_assoc]
    · rw [← mul_assoc, ha, mul_assoc, hpow _ hUstar, ← mul_assoc]

private def conjByUnitaryX {D : Type*} [CStarAlgebra D] (v : unitary D) : D →⋆ₐ[ℂ] D where
  toFun d := (v : D) * d * star (v : D)
  map_one' := by rw [mul_one, v.2.2]
  map_mul' x y := by
    calc (v : D) * (x * y) * star (v : D)
        = (v : D) * x * (star (v : D) * (v : D)) * y * star (v : D) := by
          rw [v.2.1, mul_one]; simp only [mul_assoc]
      _ = ((v : D) * x * star (v : D)) * ((v : D) * y * star (v : D)) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' x y := by rw [mul_add, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, v.2.2]
  map_star' x := by simp only [star_mul, star_star, mul_assoc]

/-- Internal bundled fiber model at a point $x \in X$ for the recursive crossed-product
construction of `TwistedTorusBundle`. -/
structure TwistedFiberStep {X : Type} [TopologicalSpace X] [CompactSpace X]
    {k : ℕ} (θ : X → Matrix (Fin k) (Fin k) ℝ) {B : Type} [CStarAlgebra B]
    (ι : C(X, ℂ) →⋆ₐ[ℂ] B) (U : Fin k → unitary B) (x : X) : Type 1 where
  /-- Fiber $C^*$-algebra model at $x$. -/
  MF : Type
  /-- $C^*$-algebra instance on `MF`. -/
  instMF : CStarAlgebra MF
  /-- Fiber evaluation homomorphism `B →⋆ₐ[ℂ] MF`. -/
  mev : B →⋆ₐ[ℂ] MF
  /-- Compatibility with `C(X, ℂ)`. -/
  mevι : ∀ f, mev (ι f) = f x • (1 : MF)
  /-- Universal property of `MF` as $A_{\theta(x)}$. -/
  munivF : ∀ {D : Type} [CStarAlgebra D] (v : Fin k → unitary D), IsTwistedUnitaryFamily (θ x) v →
    ∃! φ : MF →⋆ₐ[ℂ] D, ∀ j, φ (mev (U j : B)) = (v j : D)
  /-- Bijectivity on $K_0$ and $K_1$ whenever `X` is contractible. -/
  hK : ContractibleSpace X →
    Function.Bijective (NonUnitalK0.map mev.toNonUnitalStarAlgHom) ∧
    Function.Bijective (NonUnitalK1.map mev.toNonUnitalStarAlgHom)

attribute [local instance] TwistedFiberStep.instMF

/-- Internal recursive package constructing `TwistedTorusBundle` via iterated integer crossed
products. -/
structure TwistedBundlePack {X : Type} [TopologicalSpace X] [CompactSpace X]
    {k : ℕ} (θ : X → Matrix (Fin k) (Fin k) ℝ) (hθ : Continuous θ) : Type 1 where
  /-- Underlying $C^*$-algebra carrier. -/
  carrier : Type
  /-- $C^*$-algebra structure on `carrier`. -/
  instCStar : CStarAlgebra carrier
  /-- Central inclusion of `C(X, ℂ)`. -/
  centerIncl : C(X, ℂ) →⋆ₐ[ℂ] carrier
  /-- Global unitary generators. -/
  gen : Fin k → unitary carrier
  /-- Centrality of `centerIncl`. -/
  center_comm : ∀ f b, centerIncl f * b = b * centerIncl f
  /-- Twisted commutation relations. -/
  gen_rel : ∀ j l, (gen j : carrier) * (gen l : carrier) =
    centerIncl (twistedBundlePhase hθ j l) * ((gen l : carrier) * (gen j : carrier))
  /-- Universal property of `carrier`. -/
  univ : ∀ {D : Type} [CStarAlgebra D] (ι' : C(X, ℂ) →⋆ₐ[ℂ] D) (V : Fin k → unitary D),
    (∀ f d, ι' f * d = d * ι' f) →
    (∀ j l, (V j : D) * (V l : D) =
      ι' (twistedBundlePhase hθ j l) * ((V l : D) * (V j : D))) →
    ∃! Φ : carrier →⋆ₐ[ℂ] D,
      (∀ f, Φ (centerIncl f) = ι' f) ∧ ∀ j, Φ (gen j : carrier) = (V j : D)
  /-- Inductive fiber models carrying $K_0$/$K_1$ bijectivity on contractible bases. -/
  fiberStep : ∀ x : X, @TwistedFiberStep X _ _ k θ carrier instCStar centerIncl gen x

attribute [local instance] TwistedBundlePack.instCStar

/-- Point evaluation on $C(X, \mathbb{C})$ as a unital $*$-homomorphism. -/
noncomputable def evalPointCX {X : Type} [TopologicalSpace X]
    (x : X) : C(X, ℂ) →⋆ₐ[ℂ] ℂ where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Over a compact contractible space $X$, point evaluation $C(X, \mathbb{C}) \to \mathbb{C}$
induces isomorphisms on both non-unital $K_0$ and $K_1$. -/
lemma evalPointCX_k0_k1_bijective {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ContractibleSpace X] (x₀ : X) :
    Function.Bijective (NonUnitalK0.map (evalPointCX x₀).toNonUnitalStarAlgHom) ∧
      Function.Bijective (NonUnitalK1.map (evalPointCX x₀).toNonUnitalStarAlgHom) := by
  let constC : ℂ →⋆ₐ[ℂ] C(X, ℂ) :=
    { toFun := ContinuousMap.const X, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl,
      map_star' := fun _ ↦ rfl }
  obtain ⟨y₀, ⟨H₁⟩⟩ := id_nullhomotopic X
  obtain ⟨γ⟩ := PathConnectedSpace.joined y₀ x₀
  let H₂ : ContinuousMap.Homotopy (ContinuousMap.const X y₀) (ContinuousMap.const X x₀) :=
    { toFun := fun p ↦ γ p.1
      continuous_toFun := γ.continuous.comp continuous_fst
      map_zero_left := fun _ ↦ γ.source
      map_one_left := fun _ ↦ γ.target }
  let H := H₁.trans H₂
  let Halg (t : unitInterval) : C(X, ℂ) →⋆ₙₐ[ℂ] C(X, ℂ) :=
    { toFun := fun f ↦ ⟨fun x ↦ f (H (t, x)),
        f.continuous.comp (H.continuous.comp (continuous_const.prodMk continuous_id))⟩
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  have hHcont (f : C(X, ℂ)) : Continuous fun t : unitInterval ↦ Halg t f := by
    let F : C(unitInterval × X, ℂ) := ⟨fun p ↦ f (H p), f.continuous.comp H.continuous⟩
    exact (ContinuousMap.curry F).continuous
  have hH0 : Halg 0 = NonUnitalStarAlgHom.id ℂ C(X, ℂ) := by
    ext f x; change f (H.toFun (0, x)) = f x; rw [H.map_zero_left]; rfl
  have hH1 : Halg 1 = constC.toNonUnitalStarAlgHom.comp (evalPointCX x₀).toNonUnitalStarAlgHom := by
    ext f x; change f (H.toFun (1, x)) = f x₀; rw [H.map_one_left]; rfl
  have hcompR : (evalPointCX x₀).toNonUnitalStarAlgHom.comp constC.toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ ℂ := NonUnitalStarAlgHom.ext fun _ ↦ rfl
  have hk0_L : (NonUnitalK0.map constC.toNonUnitalStarAlgHom).comp
      (NonUnitalK0.map (evalPointCX x₀).toNonUnitalStarAlgHom) = AddMonoidHom.id _ := by
    rw [← NonUnitalK0.map_comp, ← hH1, ← NonUnitalK0.map_eq_of_homotopy hHcont, hH0,
      NonUnitalK0.map_id]
  have hk0_R : (NonUnitalK0.map (evalPointCX x₀).toNonUnitalStarAlgHom).comp
      (NonUnitalK0.map constC.toNonUnitalStarAlgHom) = AddMonoidHom.id _ := by
    rw [← NonUnitalK0.map_comp, hcompR, NonUnitalK0.map_id]
  have hk1_L : (NonUnitalK1.map constC.toNonUnitalStarAlgHom).comp
      (NonUnitalK1.map (evalPointCX x₀).toNonUnitalStarAlgHom) = AddMonoidHom.id _ := by
    rw [← NonUnitalK1.map_comp, ← hH1, ← NonUnitalK1.map_eq_of_homotopy hHcont, hH0,
      NonUnitalK1.map_id]
  have hk1_R : (NonUnitalK1.map (evalPointCX x₀).toNonUnitalStarAlgHom).comp
      (NonUnitalK1.map constC.toNonUnitalStarAlgHom) = AddMonoidHom.id _ := by
    rw [← NonUnitalK1.map_comp, hcompR, NonUnitalK1.map_id]
  exact ⟨⟨Function.LeftInverse.injective (g := NonUnitalK0.map constC.toNonUnitalStarAlgHom)
        (DFunLike.congr_fun hk0_L),
      Function.RightInverse.surjective (g := NonUnitalK0.map constC.toNonUnitalStarAlgHom)
        (DFunLike.congr_fun hk0_R)⟩,
    ⟨Function.LeftInverse.injective (g := NonUnitalK1.map constC.toNonUnitalStarAlgHom)
        (DFunLike.congr_fun hk1_L),
      Function.RightInverse.surjective (g := NonUnitalK1.map constC.toNonUnitalStarAlgHom)
        (DFunLike.congr_fun hk1_R)⟩⟩

/-- Base case ($n = 0$) of the twisted bundle pack: $C(X, \mathbb{C})$ with point evaluations. -/
noncomputable def twistedBundlePackZero {X : Type} [TopologicalSpace X] [CompactSpace X]
    (θ : X → Matrix (Fin 0) (Fin 0) ℝ) (hθ : Continuous θ) : TwistedBundlePack θ hθ where
  carrier := C(X, ℂ)
  instCStar := inferInstance
  centerIncl := StarAlgHom.id ℂ C(X, ℂ)
  gen := Fin.elim0
  center_comm f b := mul_comm f b
  gen_rel j := j.elim0
  univ ι' _ _ _ := ⟨ι', ⟨fun _ ↦ rfl, fun j ↦ j.elim0⟩, fun _ ⟨hΦ, _⟩ ↦ StarAlgHom.ext hΦ⟩
  fiberStep x :=
    { MF := ℂ
      instMF := inferInstance
      mev := evalPointCX x
      mevι := fun f ↦ (mul_one (f x)).symm
      munivF := fun {D} _ _ _ ↦ by
        let φ : ℂ →⋆ₐ[ℂ] D :=
          { toFun := fun c ↦ c • (1 : D), map_one' := one_smul ℂ _,
            map_mul' := fun _ _ ↦ by rw [smul_mul_smul_comm, mul_one],
            map_zero' := zero_smul ℂ _, map_add' := fun a b ↦ add_smul a b _,
            commutes' := fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm,
            map_star' := fun _ ↦ by rw [star_smul, star_one] }
        refine ⟨φ, fun j ↦ j.elim0, fun ψ _ ↦ StarAlgHom.ext fun c ↦ ?_⟩
        change ψ c = c • (1 : D)
        conv_lhs => rw [show c = c • (1 : ℂ) by simp, map_smul, map_one]
      hK := fun _ ↦ evalPointCX_k0_k1_bijective x }

/-- Fiber automorphism $\alpha_F \in \mathrm{Aut}(M_F)$ intertwining `step.mev` with $\alpha_B$. -/
private noncomputable def twistedBundleFiberAutoSucc {X : Type} [TopologicalSpace X]
    [CompactSpace X] {k : ℕ} (θ : X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hθ : Continuous θ)
    (prev : TwistedBundlePack (subThetaX θ) (subThetaX_continuous hθ))
    (αB : prev.carrier ≃⋆ₐ[ℂ] prev.carrier)
    (hαB_cent : ∀ f : C(X, ℂ), αB (prev.centerIncl f) = prev.centerIncl f)
    (hαB_gen : ∀ j : Fin k, αB (prev.gen j : prev.carrier) =
      prev.centerIncl (twistedBundlePhase hθ (Fin.last k) j.castSucc) *
        (prev.gen j : prev.carrier))
    (x : X) :
    { αF : (prev.fiberStep x).MF ≃⋆ₐ[ℂ] (prev.fiberStep x).MF //
      (∀ b : prev.carrier, (prev.fiberStep x).mev (αB b) = αF ((prev.fiberStep x).mev b)) ∧
      (∀ j : Fin k, αF ((prev.fiberStep x).mev (prev.gen j : prev.carrier)) =
        torusPhase (θ x (Fin.last k) j.castSucc) •
          (prev.fiberStep x).mev (prev.gen j : prev.carrier)) } := by
  let hθ' := subThetaX_continuous hθ
  let MB := prev.carrier
  let step := prev.fiberStep x
  let MF := step.MF
  let _ : CStarAlgebra MF := step.instMF
  let mev : MB →⋆ₐ[ℂ] MF := step.mev
  let mevι := step.mevι
  let munivF := @step.munivF
  let uF : Fin k → unitary MF := fun j ↦ Unitary.mapStarAlgHom mev (prev.gen j)
  have huF_rel : IsTwistedUnitaryFamily (subThetaX θ x) uF := fun j l ↦ by
    change mev (prev.gen j : MB) * mev (prev.gen l : MB) = _
    rw [← map_mul, prev.gen_rel j l, map_mul, mevι, map_mul, smul_mul_assoc, one_mul]; rfl
  let cF : Fin k → ℂ := fun j ↦ torusPhase (θ x (Fin.last k) j.castSucc)
  let mkF (sgn : Bool) : Fin k → unitary MF := fun j ↦
    let c := if sgn then cF j else star (cF j)
    ⟨c • (uF j : MF), by
      rw [Unitary.mem_iff]; cases sgn <;> simp only [c, ↓reduceIte, Bool.false_eq_true]
      · exact ⟨by rw [star_smul, star_star, smul_mul_smul_comm, torusPhase_mul_star,
            (uF j).2.1, one_smul],
          by rw [star_smul, star_star, smul_mul_smul_comm, star_mul_torusPhase,
            (uF j).2.2, one_smul]⟩
      · exact ⟨by rw [star_smul, smul_mul_smul_comm, star_mul_torusPhase, (uF j).2.1, one_smul],
          by rw [star_smul, smul_mul_smul_comm, torusPhase_mul_star, (uF j).2.2, one_smul]⟩⟩
  have hrelF (sgn : Bool) : IsTwistedUnitaryFamily (subThetaX θ x) (mkF sgn) := by
    intro j l; cases sgn <;>
    · change (_ • (uF j : MF)) * (_ • (uF l : MF)) = _
      rw [smul_mul_smul_comm, smul_mul_smul_comm, huF_rel j l, smul_smul, smul_smul]
      congr 1; ring
  have hFf := munivF (mkF true) (hrelF true)
  have hFi := munivF (mkF false) (hrelF false)
  let αFfwd := Classical.choose hFf; have hαFf := (Classical.choose_spec hFf).1
  let αFinv := Classical.choose hFi; have hαFi := (Classical.choose_spec hFi).1
  have hFL : αFinv.comp αFfwd = StarAlgHom.id ℂ MF := by
    obtain ⟨_, _, hu⟩ := munivF uF huF_rel
    refine (hu (αFinv.comp αFfwd) fun j ↦ ?_).trans (hu (StarAlgHom.id ℂ MF) fun _ ↦ rfl).symm
    change αFinv (αFfwd (mev (prev.gen j : MB))) = mev (prev.gen j : MB)
    rw [hαFf]; change αFinv (cF j • mev (prev.gen j : MB)) = _
    rw [map_smul, hαFi]; change cF j • (star (cF j) • mev (prev.gen j : MB)) = _
    rw [smul_smul, torusPhase_mul_star, one_smul]
  have hFR : αFfwd.comp αFinv = StarAlgHom.id ℂ MF := by
    obtain ⟨_, _, hu⟩ := munivF uF huF_rel
    refine (hu (αFfwd.comp αFinv) fun j ↦ ?_).trans (hu (StarAlgHom.id ℂ MF) fun _ ↦ rfl).symm
    change αFfwd (αFinv (mev (prev.gen j : MB))) = mev (prev.gen j : MB)
    rw [hαFi]; change αFfwd (star (cF j) • mev (prev.gen j : MB)) = _
    rw [map_smul, hαFf]; change star (cF j) • (cF j • mev (prev.gen j : MB)) = _
    rw [smul_smul, star_mul_torusPhase, one_smul]
  let αF : MF ≃⋆ₐ[ℂ] MF :=
    { toFun := αFfwd, invFun := αFinv, left_inv := DFunLike.congr_fun hFL,
      right_inv := DFunLike.congr_fun hFR, map_mul' := αFfwd.map_mul',
      map_add' := αFfwd.map_add', map_smul' := map_smul αFfwd, map_star' := αFfwd.map_star' }
  have hequiv : ∀ b : MB, mev (αB b) = αF (mev b) := by
    let ιF : C(X, ℂ) →⋆ₐ[ℂ] MF :=
      { toFun := fun f ↦ f x • (1 : MF), map_one' := one_smul ℂ _,
        map_mul' := fun f g ↦ by
          change (f x * g x) • (1 : MF) = (f x • (1 : MF)) * (g x • (1 : MF))
          rw [smul_mul_smul_comm, mul_one],
        map_zero' := zero_smul ℂ _,
        map_add' := fun f g ↦ add_smul (f x) (g x) (1 : MF),
        commutes' := fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm,
        map_star' := fun f ↦ by
          change star (f x) • (1 : MF) = star (f x • (1 : MF))
          rw [star_smul, star_one] }
    have hcentF : ∀ f (a : MF), ιF f * a = a * ιF f := fun f a ↦ by
      change (f x • (1 : MF)) * a = a * (f x • (1 : MF))
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    have hrelF' : ∀ j l, (mkF true j : MF) * (mkF true l : MF) =
        ιF (twistedBundlePhase hθ' j l) * ((mkF true l : MF) * (mkF true j : MF)) := fun j l ↦ by
      have hsm : ιF (twistedBundlePhase hθ' j l) * ((mkF true l : MF) * (mkF true j : MF)) =
          Complex.exp (2 * Real.pi * Complex.I * subThetaX θ x j l) •
            ((mkF true l : MF) * (mkF true j : MF)) := by
        change (twistedBundlePhase hθ' j l x • (1 : MF)) * _ = _
        rw [smul_mul_assoc, one_mul, twistedBundlePhase_apply]
      rw [hsm]; exact hrelF true j l
    obtain ⟨_, _, hu⟩ := prev.univ ιF (mkF true) hcentF hrelF'
    have heq : mev.comp αB.toStarAlgHom = αF.toStarAlgHom.comp mev :=
      (hu (mev.comp αB.toStarAlgHom) ⟨fun f ↦ by
        change mev (αB (prev.centerIncl f)) = _; rw [hαB_cent, mevι]; rfl,
        fun j ↦ by
          change mev (αB (prev.gen j : MB)) = cF j • mev (prev.gen j : MB)
          rw [hαB_gen, map_mul, mevι, smul_mul_assoc, one_mul]; rfl⟩).trans
      (hu (αF.toStarAlgHom.comp mev) ⟨fun f ↦ by
        change αF (mev (prev.centerIncl f)) = _; rw [mevι, map_smul, map_one]; rfl,
        fun j ↦ hαFf j⟩).symm
    exact DFunLike.congr_fun heq
  exact ⟨αF, hequiv, hαFf⟩

/-- Helper constructing the crossed-product fiber step for `twistedBundlePackSucc`. -/
noncomputable def twistedBundleFiberStepSucc {X : Type} [TopologicalSpace X]
    [CompactSpace X] {k : ℕ} (θ : X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hθ : Continuous θ)
    (prev : TwistedBundlePack (subThetaX θ) (subThetaX_continuous hθ))
    (αB : prev.carrier ≃⋆ₐ[ℂ] prev.carrier)
    (hαB_cent : ∀ f : C(X, ℂ), αB (prev.centerIncl f) = prev.centerIncl f)
    (hαB_gen : ∀ j : Fin k, αB (prev.gen j : prev.carrier) =
      prev.centerIncl (twistedBundlePhase hθ (Fin.last k) j.castSucc) *
        (prev.gen j : prev.carrier))
    (x : X) :
    TwistedFiberStep θ ((IntCrossedProduct.ofA prev.carrier αB).comp prev.centerIncl)
      (Fin.lastCases
        ⟨IntCrossedProduct.unitaryU prev.carrier αB,
          IntCrossedProduct.unitaryU_star_mul, IntCrossedProduct.unitaryU_mul_star⟩
        (fun j ↦
          Unitary.mapStarAlgHom (IntCrossedProduct.ofA prev.carrier αB) (prev.gen j))) x := by
  let MB := prev.carrier
  let step := prev.fiberStep x
  let MF := step.MF
  let _ : CStarAlgebra MF := step.instMF
  let mev : MB →⋆ₐ[ℂ] MF := step.mev
  let mevι := step.mevι
  let munivF := @step.munivF
  let hK := step.hK
  let autoPack := twistedBundleFiberAutoSucc θ hθ prev αB hαB_cent hαB_gen x
  let αF : MF ≃⋆ₐ[ℂ] MF := autoPack.1
  have hequiv : ∀ b : MB, mev (αB b) = αF (mev b) := autoPack.2.1
  have hαF_gen : ∀ j : Fin k, αF (mev (prev.gen j : MB)) =
      torusPhase (θ x (Fin.last k) j.castSucc) • mev (prev.gen j : MB) := autoPack.2.2
  let mev' := IntCrossedProduct.map mev hequiv
  refine
    { MF := IntCrossedProduct MF αF
      instMF := inferInstance
      mev := mev'
      mevι := fun f ↦ by
        change mev' (IntCrossedProduct.ofA MB αB (prev.centerIncl f)) = _
        rw [IntCrossedProduct.map_ofA, mevι, map_smul, map_one]
      munivF := fun {D} _ v hv ↦ ?_
      hK := fun hc ↦ intCrossedProduct_map_k0_k1_bijective mev hequiv (hK hc).1 (hK hc).2 }
  obtain ⟨φ₀, hφ₀, hφ₀u⟩ := munivF (fun j ↦ v j.castSucc) (fun j l ↦ hv j.castSucc l.castSucc)
  have hcovF : ∀ a : MF, (v (Fin.last k) : D) * φ₀ a = φ₀ (αF a) * (v (Fin.last k) : D) := by
    let cv := conjByUnitaryX (v (Fin.last k))
    have hconj : cv.comp φ₀ = φ₀.comp αF.toStarAlgHom := by
      have hvrel : IsTwistedUnitaryFamily (subThetaX θ x)
          (fun j ↦ Unitary.mapStarAlgHom cv (v j.castSucc)) := fun j l ↦ by
        change cv (v j.castSucc : D) * cv (v l.castSucc : D) = _
        rw [← map_mul, hv j.castSucc l.castSucc, map_smul, map_mul]; rfl
      obtain ⟨_, _, hu⟩ := munivF (fun j ↦ Unitary.mapStarAlgHom cv (v j.castSucc)) hvrel
      refine (hu (cv.comp φ₀) fun j ↦ by
          change cv (φ₀ (mev (prev.gen j : MB))) = cv (v j.castSucc : D); rw [hφ₀]).trans
        (hu (φ₀.comp αF.toStarAlgHom) fun j ↦ by
          change φ₀ (αF (mev (prev.gen j : MB))) =
            (v (Fin.last k) : D) * (v j.castSucc : D) * star (v (Fin.last k) : D)
          rw [hαF_gen, map_smul, hφ₀, hv (Fin.last k) j.castSucc, smul_mul_assoc,
            mul_assoc (v j.castSucc : D), (v (Fin.last k)).2.2, mul_one]; rfl).symm
    intro a
    have ha := DFunLike.congr_fun hconj a
    change (v (Fin.last k) : D) * φ₀ a * star (v (Fin.last k) : D) = φ₀ (αF a) at ha
    calc (v (Fin.last k) : D) * φ₀ a
        = ((v (Fin.last k) : D) * φ₀ a * star (v (Fin.last k) : D)) * (v (Fin.last k) : D) := by
          rw [mul_assoc, (v (Fin.last k)).2.1, mul_one]
      _ = φ₀ (αF a) * (v (Fin.last k) : D) := by rw [ha]
  let φ := IntCrossedProduct.lift φ₀ (v (Fin.last k) : D)
    (v (Fin.last k)).2.1 (v (Fin.last k)).2.2 hcovF
  refine ⟨φ, fun j ↦ Fin.lastCases (by
      simp only [Fin.lastCases_last]
      change φ (mev' (IntCrossedProduct.unitaryU MB αB)) = _
      rw [IntCrossedProduct.map_unitaryU]
      exact IntCrossedProduct.lift_unitaryU φ₀ _ _ _ _)
    (fun j' ↦ by
      simp only [Fin.lastCases_castSucc]
      change φ (mev' (IntCrossedProduct.ofA MB αB (prev.gen j' : MB))) = _
      rw [IntCrossedProduct.map_ofA]
      exact (IntCrossedProduct.lift_ofA _ _ _ _ _ _).trans (hφ₀ j'))
    j, fun ψ hψ ↦ ?_⟩
  have hψ₀ : ψ.comp (IntCrossedProduct.ofA MF αF) = φ₀ :=
    hφ₀u (ψ.comp (IntCrossedProduct.ofA MF αF)) fun j' ↦ by
      have hj := hψ j'.castSucc; simp only [Fin.lastCases_castSucc] at hj
      change ψ (mev' (IntCrossedProduct.ofA MB αB (prev.gen j' : MB))) = _ at hj
      rwa [IntCrossedProduct.map_ofA] at hj
  exact IntCrossedProduct.hom_ext
    (fun a ↦ by rw [IntCrossedProduct.lift_ofA]; exact DFunLike.congr_fun hψ₀ a)
    (by
      rw [IntCrossedProduct.lift_unitaryU]
      have hl := hψ (Fin.last k); simp only [Fin.lastCases_last] at hl
      change ψ (mev' (IntCrossedProduct.unitaryU MB αB)) = _ at hl
      rwa [IntCrossedProduct.map_unitaryU] at hl)

/-- Inductive crossed-product step ($n = k + 1$) of the twisted bundle pack. -/
noncomputable def twistedBundlePackSucc {X : Type} [TopologicalSpace X] [CompactSpace X]
    {k : ℕ} (θ : X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hθ : Continuous θ)
    (halt : ∀ x, (θ x).IsAlternating)
    (prev : TwistedBundlePack (subThetaX θ) (subThetaX_continuous hθ)) :
    TwistedBundlePack θ hθ := by
  let hθ' := subThetaX_continuous hθ
  let MB := prev.carrier
  let pB : Fin k → MB := fun j ↦ prev.centerIncl (twistedBundlePhase hθ (Fin.last k) j.castSucc)
  have hpB_sm : ∀ j, star (pB j) * pB j = 1 := fun j ↦ by
    change star (prev.centerIncl _) * prev.centerIncl _ = 1
    rw [← map_star, ← map_mul, twistedBundlePhase_star_mul, map_one]
  have hpB_ms : ∀ j, pB j * star (pB j) = 1 := fun j ↦ by
    change prev.centerIncl _ * star (prev.centerIncl _) = 1
    rw [← map_star, ← map_mul, twistedBundlePhase_mul_star, map_one]
  have hpB_c : ∀ j b, pB j * b = b * pB j := fun j b ↦ prev.center_comm _ b
  have hpB_sc : ∀ j b, star (pB j) * b = b * star (pB j) := fun j b ↦ by
    change star (prev.centerIncl _) * b = b * star (prev.centerIncl _)
    rw [← map_star]; exact prev.center_comm _ b
  let mkTwisted (sgn : Bool) : Fin k → unitary MB := fun j ↦
    let q := if sgn then pB j else star (pB j)
    ⟨q * (prev.gen j : MB), by
      rw [Unitary.mem_iff]; cases sgn <;> simp only [q, ↓reduceIte, Bool.false_eq_true]
      · exact ⟨by rw [star_mul, star_star, mul_assoc, ← mul_assoc (pB j), hpB_ms, one_mul,
            (prev.gen j).2.1],
          by rw [star_mul, star_star, mul_assoc, ← mul_assoc (prev.gen j : MB), (prev.gen j).2.2,
            one_mul, hpB_sm]⟩
      · exact ⟨by rw [star_mul, mul_assoc, ← mul_assoc (star (pB j)), hpB_sm, one_mul,
            (prev.gen j).2.1],
          by rw [star_mul, mul_assoc, ← mul_assoc (prev.gen j : MB), (prev.gen j).2.2,
            one_mul, hpB_ms]⟩⟩
  have hrelTw (sgn : Bool) : ∀ j l, (mkTwisted sgn j : MB) * (mkTwisted sgn l : MB) =
      prev.centerIncl (twistedBundlePhase hθ' j l) *
        ((mkTwisted sgn l : MB) * (mkTwisted sgn j : MB)) := by
    intro j l; cases sgn
    · change (star (pB j) * (prev.gen j : MB)) * (star (pB l) * (prev.gen l : MB)) = _
      calc (star (pB j) * (prev.gen j : MB)) * (star (pB l) * (prev.gen l : MB))
          = star (pB j) * ((prev.gen j : MB) * star (pB l)) * (prev.gen l : MB) := by
            simp only [mul_assoc]
        _ = star (pB j) * star (pB l) * ((prev.gen j : MB) * (prev.gen l : MB)) := by
            rw [← hpB_sc]; simp only [mul_assoc]
        _ = star (pB j) * star (pB l) * (prev.centerIncl (twistedBundlePhase hθ' j l) *
              ((prev.gen l : MB) * (prev.gen j : MB))) := by rw [prev.gen_rel j l]
        _ = prev.centerIncl (twistedBundlePhase hθ' j l) *
              ((star (pB l) * (prev.gen l : MB)) * (star (pB j) * (prev.gen j : MB))) := by
            have h1 : star (pB j) * star (pB l) = star (pB l) * star (pB j) :=
              hpB_sc j (star (pB l))
            have h2 : (star (pB l) * star (pB j)) *
                prev.centerIncl (twistedBundlePhase hθ' j l) =
                prev.centerIncl (twistedBundlePhase hθ' j l) * (star (pB l) * star (pB j)) :=
              (prev.center_comm _ _).symm
            rw [h1, ← mul_assoc, h2]
            simp only [mul_assoc]
            rw [← mul_assoc (star (pB j)) (prev.gen l : MB), hpB_sc j (prev.gen l : MB), mul_assoc]
    · change (pB j * (prev.gen j : MB)) * (pB l * (prev.gen l : MB)) = _
      calc (pB j * (prev.gen j : MB)) * (pB l * (prev.gen l : MB))
          = pB j * ((prev.gen j : MB) * pB l) * (prev.gen l : MB) := by simp only [mul_assoc]
        _ = pB j * pB l * ((prev.gen j : MB) * (prev.gen l : MB)) := by
            rw [← hpB_c]; simp only [mul_assoc]
        _ = pB j * pB l * (prev.centerIncl (twistedBundlePhase hθ' j l) *
              ((prev.gen l : MB) * (prev.gen j : MB))) := by rw [prev.gen_rel j l]
        _ = prev.centerIncl (twistedBundlePhase hθ' j l) *
              ((pB l * (prev.gen l : MB)) * (pB j * (prev.gen j : MB))) := by
            have h1 : pB j * pB l = pB l * pB j := hpB_c j (pB l)
            have h2 : (pB l * pB j) * prev.centerIncl (twistedBundlePhase hθ' j l) =
                prev.centerIncl (twistedBundlePhase hθ' j l) * (pB l * pB j) :=
              (prev.center_comm _ _).symm
            rw [h1, ← mul_assoc, h2]
            simp only [mul_assoc]
            rw [← mul_assoc (pB j) (prev.gen l : MB), hpB_c j (prev.gen l : MB), mul_assoc]
  have hfwd := prev.univ prev.centerIncl (mkTwisted true) prev.center_comm (hrelTw true)
  have hinv := prev.univ prev.centerIncl (mkTwisted false) prev.center_comm (hrelTw false)
  let αBfwd := Classical.choose hfwd; have hαf := (Classical.choose_spec hfwd).1
  let αBinv := Classical.choose hinv; have hαi := (Classical.choose_spec hinv).1
  have hBL : αBinv.comp αBfwd = StarAlgHom.id ℂ MB := by
    obtain ⟨_, _, hu⟩ := prev.univ prev.centerIncl prev.gen prev.center_comm prev.gen_rel
    refine (hu (αBinv.comp αBfwd) ⟨fun f ↦ by
        change αBinv (αBfwd (prev.centerIncl f)) = prev.centerIncl f
        rw [hαf.1, hαi.1], fun j ↦ ?_⟩).trans
      (hu (StarAlgHom.id ℂ MB) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩).symm
    change αBinv (αBfwd (prev.gen j : MB)) = (prev.gen j : MB)
    rw [hαf.2]; change αBinv (pB j * (prev.gen j : MB)) = _
    rw [map_mul, hαi.1, hαi.2]; change pB j * (star (pB j) * (prev.gen j : MB)) = _
    rw [← mul_assoc, hpB_ms, one_mul]
  have hBR : αBfwd.comp αBinv = StarAlgHom.id ℂ MB := by
    obtain ⟨_, _, hu⟩ := prev.univ prev.centerIncl prev.gen prev.center_comm prev.gen_rel
    refine (hu (αBfwd.comp αBinv) ⟨fun f ↦ by
        change αBfwd (αBinv (prev.centerIncl f)) = prev.centerIncl f
        rw [hαi.1, hαf.1], fun j ↦ ?_⟩).trans
      (hu (StarAlgHom.id ℂ MB) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩).symm
    change αBfwd (αBinv (prev.gen j : MB)) = (prev.gen j : MB)
    rw [hαi.2]; change αBfwd (star (pB j) * (prev.gen j : MB)) = _
    rw [map_mul, map_star, hαf.1, hαf.2]; change star (pB j) * (pB j * (prev.gen j : MB)) = _
    rw [← mul_assoc, hpB_sm, one_mul]
  let αB : MB ≃⋆ₐ[ℂ] MB :=
    { toFun := αBfwd, invFun := αBinv, left_inv := DFunLike.congr_fun hBL,
      right_inv := DFunLike.congr_fun hBR, map_mul' := αBfwd.map_mul',
      map_add' := αBfwd.map_add', map_smul' := map_smul αBfwd, map_star' := αBfwd.map_star' }
  let ι' : C(X, ℂ) →⋆ₐ[ℂ] IntCrossedProduct MB αB :=
    (IntCrossedProduct.ofA MB αB).comp prev.centerIncl
  let U' : Fin (k + 1) → unitary (IntCrossedProduct MB αB) :=
    Fin.lastCases
      ⟨IntCrossedProduct.unitaryU MB αB,
        IntCrossedProduct.unitaryU_star_mul, IntCrossedProduct.unitaryU_mul_star⟩
      (fun j ↦ Unitary.mapStarAlgHom (IntCrossedProduct.ofA MB αB) (prev.gen j))
  have hcent' : ∀ f y, ι' f * y = y * ι' f := fun f y ↦
    ofA_comm_of_central_fixed (prev.center_comm f) (hαf.1 f) y
  have hrel' : ∀ j l, (U' j : IntCrossedProduct MB αB) * (U' l : IntCrossedProduct MB αB) =
      ι' (twistedBundlePhase hθ j l) *
        ((U' l : IntCrossedProduct MB αB) * (U' j : IntCrossedProduct MB αB)) := by
    intro j l
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · refine Fin.lastCases ?_ (fun l' ↦ ?_) l
      · simp only [U', Fin.lastCases_last, twistedBundlePhase_diag hθ halt, map_one, one_mul]
      · simp only [U', Fin.lastCases_last, Fin.lastCases_castSucc]
        change IntCrossedProduct.unitaryU MB αB *
            IntCrossedProduct.ofA MB αB (prev.gen l' : MB) =
          ι' (twistedBundlePhase hθ (Fin.last k) l'.castSucc) *
            (IntCrossedProduct.ofA MB αB (prev.gen l' : MB) * IntCrossedProduct.unitaryU MB αB)
        rw [IntCrossedProduct.unitaryU_mul_ofA]
        change IntCrossedProduct.ofA MB αB (αBfwd (prev.gen l' : MB)) * _ = _
        rw [hαf.2]; change IntCrossedProduct.ofA MB αB (pB l' * (prev.gen l' : MB)) * _ = _
        rw [map_mul, mul_assoc]; rfl
    · refine Fin.lastCases ?_ (fun l' ↦ ?_) l
      · simp only [U', Fin.lastCases_last, Fin.lastCases_castSucc]
        have hrev : IntCrossedProduct.unitaryU MB αB *
            IntCrossedProduct.ofA MB αB (prev.gen j' : MB) =
            ι' (twistedBundlePhase hθ (Fin.last k) j'.castSucc) *
              (IntCrossedProduct.ofA MB αB (prev.gen j' : MB) *
                IntCrossedProduct.unitaryU MB αB) := by
          rw [IntCrossedProduct.unitaryU_mul_ofA]
          change IntCrossedProduct.ofA MB αB (αBfwd (prev.gen j' : MB)) * _ = _
          rw [hαf.2]; change IntCrossedProduct.ofA MB αB (pB j' * (prev.gen j' : MB)) * _ = _
          rw [map_mul, mul_assoc]; rfl
        change IntCrossedProduct.ofA MB αB (prev.gen j' : MB) *
            IntCrossedProduct.unitaryU MB αB =
          ι' (twistedBundlePhase hθ j'.castSucc (Fin.last k)) *
            (IntCrossedProduct.unitaryU MB αB * IntCrossedProduct.ofA MB αB (prev.gen j' : MB))
        rw [hrev, ← mul_assoc, ← map_mul,
          twistedBundlePhase_swap hθ halt (Fin.last k) j'.castSucc,
          twistedBundlePhase_star_mul, map_one, one_mul]
      · simp only [U', Fin.lastCases_castSucc]
        change IntCrossedProduct.ofA MB αB (prev.gen j' : MB) *
            IntCrossedProduct.ofA MB αB (prev.gen l' : MB) =
          IntCrossedProduct.ofA MB αB (prev.centerIncl (twistedBundlePhase hθ' j' l')) *
            (IntCrossedProduct.ofA MB αB (prev.gen l' : MB) *
              IntCrossedProduct.ofA MB αB (prev.gen j' : MB))
        rw [← map_mul, ← map_mul, ← map_mul, prev.gen_rel j' l']
  have huniv' : ∀ {D : Type} [CStarAlgebra D] (ιD : C(X, ℂ) →⋆ₐ[ℂ] D) (V : Fin (k + 1) → unitary D),
      (∀ f d, ιD f * d = d * ιD f) →
      (∀ j l, (V j : D) * (V l : D) =
        ιD (twistedBundlePhase hθ j l) * ((V l : D) * (V j : D))) →
      ∃! Φ : IntCrossedProduct MB αB →⋆ₐ[ℂ] D,
        (∀ f, Φ (ι' f) = ιD f) ∧ ∀ j, Φ (U' j : IntCrossedProduct MB αB) = (V j : D) := by
    intro D _ ιD V hcentD hrelD
    obtain ⟨Φ₀, ⟨hΦ₀ι, hΦ₀U⟩, hΦ₀u⟩ := prev.univ ιD (fun j ↦ V j.castSucc) hcentD
      (fun j l ↦ hrelD j.castSucc l.castSucc)
    have hcov : ∀ b : MB, (V (Fin.last k) : D) * Φ₀ b = Φ₀ (αB b) * (V (Fin.last k) : D) := by
      let cV := conjByUnitaryX (V (Fin.last k))
      have hconj : cV.comp Φ₀ = Φ₀.comp αB.toStarAlgHom := by
        have hVrel : ∀ j l, (Unitary.mapStarAlgHom cV (V j.castSucc) : D) *
            (Unitary.mapStarAlgHom cV (V l.castSucc) : D) =
            ιD (twistedBundlePhase hθ' j l) * ((Unitary.mapStarAlgHom cV (V l.castSucc) : D) *
              (Unitary.mapStarAlgHom cV (V j.castSucc) : D)) := fun j l ↦ by
          change cV (V j.castSucc : D) * cV (V l.castSucc : D) = _
          rw [← map_mul, hrelD j.castSucc l.castSucc, map_mul, map_mul]
          have hcι : cV (ιD (twistedBundlePhase hθ j.castSucc l.castSucc)) =
              ιD (twistedBundlePhase hθ' j l) := by
            change (V (Fin.last k) : D) * ιD (twistedBundlePhase hθ' j l) *
              star (V (Fin.last k) : D) = _
            rw [← hcentD, mul_assoc, (V (Fin.last k)).2.2, mul_one]
          rw [hcι]; rfl
        obtain ⟨_, _, hu⟩ := prev.univ ιD (fun j ↦ Unitary.mapStarAlgHom cV (V j.castSucc))
          hcentD hVrel
        refine (hu (cV.comp Φ₀) ⟨fun f ↦ ?_, fun j ↦ ?_⟩).trans
          (hu (Φ₀.comp αB.toStarAlgHom) ⟨fun f ↦ ?_, fun j ↦ ?_⟩).symm
        · change (V (Fin.last k) : D) * Φ₀ (prev.centerIncl f) * star (V (Fin.last k) : D) = ιD f
          rw [hΦ₀ι, ← hcentD, mul_assoc, (V (Fin.last k)).2.2, mul_one]
        · change cV (Φ₀ (prev.gen j : MB)) = cV (V j.castSucc : D); rw [hΦ₀U]
        · change Φ₀ (αBfwd (prev.centerIncl f)) = ιD f; rw [hαf.1, hΦ₀ι]
        · change Φ₀ (αBfwd (prev.gen j : MB)) =
            (V (Fin.last k) : D) * (V j.castSucc : D) * star (V (Fin.last k) : D)
          rw [hαf.2]; change Φ₀ (pB j * (prev.gen j : MB)) = _
          rw [map_mul, hΦ₀ι, hΦ₀U, hrelD (Fin.last k) j.castSucc, mul_assoc, mul_assoc,
            (V (Fin.last k)).2.2, mul_one]
      intro b
      have hb := DFunLike.congr_fun hconj b
      change (V (Fin.last k) : D) * Φ₀ b * star (V (Fin.last k) : D) = Φ₀ (αB b) at hb
      calc (V (Fin.last k) : D) * Φ₀ b
          = ((V (Fin.last k) : D) * Φ₀ b * star (V (Fin.last k) : D)) * (V (Fin.last k) : D) := by
            rw [mul_assoc, (V (Fin.last k)).2.1, mul_one]
        _ = Φ₀ (αB b) * (V (Fin.last k) : D) := by rw [hb]
    let Φ := IntCrossedProduct.lift Φ₀ (V (Fin.last k) : D)
      (V (Fin.last k)).2.1 (V (Fin.last k)).2.2 hcov
    refine ⟨Φ, ⟨fun f ↦ by
        change IntCrossedProduct.lift Φ₀ _ _ _ _
          (IntCrossedProduct.ofA MB αB (prev.centerIncl f)) = _
        rw [IntCrossedProduct.lift_ofA, hΦ₀ι],
      fun j ↦ Fin.lastCases (by
        simp only [U', Fin.lastCases_last]; exact IntCrossedProduct.lift_unitaryU Φ₀ _ _ _ _)
        (fun j' ↦ by
          simp only [U', Fin.lastCases_castSucc]
          change IntCrossedProduct.lift Φ₀ _ _ _ _ (IntCrossedProduct.ofA MB αB _) = _
          rw [IntCrossedProduct.lift_ofA, hΦ₀U]) j⟩,
      fun Ψ ⟨hΨι, hΨU⟩ ↦ ?_⟩
    have hΨ₀ : Ψ.comp (IntCrossedProduct.ofA MB αB) = Φ₀ :=
      hΦ₀u (Ψ.comp (IntCrossedProduct.ofA MB αB)) ⟨hΨι, fun j' ↦ by
        simpa [U'] using hΨU j'.castSucc⟩
    exact IntCrossedProduct.hom_ext
      (fun b ↦ by rw [IntCrossedProduct.lift_ofA]; exact DFunLike.congr_fun hΨ₀ b)
      (by rw [IntCrossedProduct.lift_unitaryU]; simpa [U'] using hΨU (Fin.last k))
  exact
    { carrier := IntCrossedProduct MB αB
      instCStar := inferInstance
      centerIncl := ι'
      gen := U'
      center_comm := hcent'
      gen_rel := hrel'
      univ := huniv'
      fiberStep := twistedBundleFiberStepSucc θ hθ prev αB hαf.1 hαf.2 }

/-- Recursive crossed-product construction of `TwistedBundlePack θ hθ`. -/
noncomputable def buildTwistedBundlePack {X : Type} [TopologicalSpace X] [CompactSpace X] :
    ∀ {n : ℕ} (θ : X → Matrix (Fin n) (Fin n) ℝ) (hθ : Continuous θ),
      (∀ x, (θ x).IsAlternating) → TwistedBundlePack θ hθ
  | 0, θ, hθ, _ => twistedBundlePackZero θ hθ
  | _ + 1, θ, hθ, halt =>
    twistedBundlePackSucc θ hθ halt
      (buildTwistedBundlePack (subThetaX θ) (subThetaX_continuous hθ)
        (subThetaX_isAlternating halt))

/-- The **twisted transformation groupoid $C^*$-algebra**
$C^*(\mathbb{Z}^n \times X, \omega_\theta)$ for a continuous family of alternating $n \times n$
matrices $\theta : X \to \mathrm{Alt}_n(\mathbb{R})$ over a compact space $X$, constructed as an
$n$-fold iterated crossed product starting from $C(X, \mathbb{C})$. -/
@[expose] noncomputable def TwistedTorusBundle {X : Type} [TopologicalSpace X] [CompactSpace X]
    {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ x, (θ x).IsAlternating) : Type :=
  (buildTwistedBundlePack θ hθ halt).carrier

namespace TwistedTorusBundle

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
  {θ : X → Matrix (Fin n) (Fin n) ℝ}

/-- Canonical unital $C^*$-algebra instance on `TwistedTorusBundle hθ halt`. -/
noncomputable instance instCStarAlgebra (hθ : Continuous θ)
    (halt : ∀ x, (θ x).IsAlternating) :
    CStarAlgebra (TwistedTorusBundle hθ halt) :=
  (buildTwistedBundlePack θ hθ halt).instCStar

/-- Central inclusion $\iota : C(X, \mathbb{C}) \to^{\star}_1 C^*(\mathbb{Z}^n \times X,
\omega_\theta)$. -/
@[expose] noncomputable def centerIncl (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating) :
    C(X, ℂ) →⋆ₐ[ℂ] TwistedTorusBundle hθ halt :=
  (buildTwistedBundlePack θ hθ halt).centerIncl

/-- Global generating unitaries $U_0, \dots, U_{n-1} \in \mathcal{U}(C^*(\mathbb{Z}^n \times X,
\omega_\theta))$. -/
@[expose] noncomputable def gen (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating) :
    Fin n → unitary (TwistedTorusBundle hθ halt) :=
  (buildTwistedBundlePack θ hθ halt).gen

/-- Ordered Weyl monomial $W_k = U_0^{k_0} \cdots U_{n-1}^{k_{n-1}} \in \mathcal{U}(C^*(\mathbb{Z}^n
\times X, \omega_\theta))$ for $k \in \mathbb{Z}^n$. -/
@[expose] noncomputable def weyl (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating)
    (k : Fin n → ℤ) : unitary (TwistedTorusBundle hθ halt) :=
  (List.ofFn fun j : Fin n ↦ (gen hθ halt j ^ k j : unitary (TwistedTorusBundle hθ halt))).prod

/-- The Weyl monomial at $0 \in \mathbb{Z}^n$ is $1$. -/
@[simp] theorem weyl_zero (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating) :
    weyl hθ halt 0 = 1 := by
  simp only [weyl, Pi.zero_apply, zpow_zero, List.ofFn_const, List.prod_replicate, one_pow]

/-- `centerIncl` lands in the center of `TwistedTorusBundle hθ halt`. -/
theorem centerIncl_comm (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating)
    (f : C(X, ℂ)) (b : TwistedTorusBundle hθ halt) :
    centerIncl hθ halt f * b = b * centerIncl hθ halt f :=
  (buildTwistedBundlePack θ hθ halt).center_comm f b

/-- Global twisted commutation relation $U_j U_l = \iota(\exp(2\pi i \theta_{jl})) U_l U_j$. -/
theorem gen_twist (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating) (j l : Fin n) :
    (gen hθ halt j : TwistedTorusBundle hθ halt) * (gen hθ halt l : TwistedTorusBundle hθ halt) =
      centerIncl hθ halt (twistedBundlePhase hθ j l) *
        ((gen hθ halt l : TwistedTorusBundle hθ halt) *
          (gen hθ halt j : TwistedTorusBundle hθ halt)) :=
  (buildTwistedBundlePack θ hθ halt).gen_rel j l

/-- Universal property of `TwistedTorusBundle hθ halt`: every central representation
$\iota' : C(X, \mathbb{C}) \to^{\star}_1 D$ together with unitaries $V_j \in \mathcal{U}(D)$
satisfying the twisted commutation relations extends uniquely to a unital $*$-homomorphism
$\Phi : C^*(\mathbb{Z}^n \times X, \omega_\theta) \to^{\star}_1 D$. -/
theorem existsUnique_lift (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating)
    {D : Type} [CStarAlgebra D] (ι' : C(X, ℂ) →⋆ₐ[ℂ] D) (V : Fin n → unitary D)
    (hcent : ∀ f d, ι' f * d = d * ι' f)
    (hrel : ∀ j l, (V j : D) * (V l : D) =
      ι' (twistedBundlePhase hθ j l) * ((V l : D) * (V j : D))) :
    ∃! Φ : TwistedTorusBundle hθ halt →⋆ₐ[ℂ] D,
      (∀ f, Φ (centerIncl hθ halt f) = ι' f) ∧
        ∀ j, Φ (gen hθ halt j : TwistedTorusBundle hθ halt) = (V j : D) :=
  (buildTwistedBundlePack θ hθ halt).univ ι' V hcent hrel

/-- Evaluation homomorphism $\mathrm{ev}_x : C^*(\mathbb{Z}^n \times X, \omega_\theta) \to^{\star}_1
C^*_r(\mathbb{Z}^n, \omega_{\theta(x)})$ at a point $x \in X$. -/
noncomputable def eval (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating) (x : X) :
    TwistedTorusBundle hθ halt →⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ x)) :=
  let A := TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ x))
  let ιx : C(X, ℂ) →⋆ₐ[ℂ] A :=
    { toFun := fun f ↦ f x • (1 : A)
      map_one' := one_smul ℂ _
      map_mul' := fun f g ↦ by
        change (f x * g x) • (1 : A) = (f x • (1 : A)) * (g x • (1 : A))
        rw [smul_mul_smul_comm, mul_one]
      map_zero' := zero_smul ℂ _
      map_add' := fun f g ↦ add_smul (f x) (g x) (1 : A)
      commutes' := fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm
      map_star' := fun f ↦ by
        change star (f x) • (1 : A) = star (f x • (1 : A))
        rw [star_smul, star_one] }
  Classical.choose <| existsUnique_lift hθ halt ιx
    (fun j : Fin n ↦ twistedLeftRegular (torusCocycle (θ x)) (torusLatticeGen j))
    (fun f d ↦ by
      change (f x • (1 : A)) * d = d * (f x • (1 : A))
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one])
    (fun j l ↦ by
      rw [twistedLeftRegular_torus_isTwistedUnitaryFamily (halt x) j l]
      change _ = (twistedBundlePhase hθ j l x • (1 : A)) * _
      rw [smul_mul_assoc, one_mul, twistedBundlePhase_apply])

@[simp] theorem eval_centerIncl (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating)
    (x : X) (f : C(X, ℂ)) :
    eval hθ halt x (centerIncl hθ halt f) = f x • (1 : _) := by
  let A := TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ x))
  let ιx : C(X, ℂ) →⋆ₐ[ℂ] A :=
    { toFun := fun g ↦ g x • (1 : A)
      map_one' := one_smul ℂ _
      map_mul' := fun g h ↦ by
        change (g x * h x) • (1 : A) = (g x • (1 : A)) * (h x • (1 : A))
        rw [smul_mul_smul_comm, mul_one]
      map_zero' := zero_smul ℂ _
      map_add' := fun g h ↦ add_smul (g x) (h x) (1 : A)
      commutes' := fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm
      map_star' := fun g ↦ by
        change star (g x) • (1 : A) = star (g x • (1 : A))
        rw [star_smul, star_one] }
  exact (Classical.choose_spec (existsUnique_lift hθ halt ιx
    (fun j : Fin n ↦ twistedLeftRegular (torusCocycle (θ x)) (torusLatticeGen j))
    (fun g d ↦ by
      change (g x • (1 : A)) * d = d * (g x • (1 : A))
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one])
    (fun j l ↦ by
      rw [twistedLeftRegular_torus_isTwistedUnitaryFamily (halt x) j l]
      change _ = (twistedBundlePhase hθ j l x • (1 : A)) * _
      rw [smul_mul_assoc, one_mul, twistedBundlePhase_apply]))).1.1 f

@[simp] theorem eval_gen (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating)
    (x : X) (j : Fin n) :
    eval hθ halt x (gen hθ halt j : TwistedTorusBundle hθ halt) =
      (twistedLeftRegular (torusCocycle (θ x)) (torusLatticeGen j) : _) := by
  let A := TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ x))
  let ιx : C(X, ℂ) →⋆ₐ[ℂ] A :=
    { toFun := fun g ↦ g x • (1 : A)
      map_one' := one_smul ℂ _
      map_mul' := fun g h ↦ by
        change (g x * h x) • (1 : A) = (g x • (1 : A)) * (h x • (1 : A))
        rw [smul_mul_smul_comm, mul_one]
      map_zero' := zero_smul ℂ _
      map_add' := fun g h ↦ add_smul (g x) (h x) (1 : A)
      commutes' := fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm
      map_star' := fun g ↦ by
        change star (g x) • (1 : A) = star (g x • (1 : A))
        rw [star_smul, star_one] }
  exact (Classical.choose_spec (existsUnique_lift hθ halt ιx
    (fun i : Fin n ↦ twistedLeftRegular (torusCocycle (θ x)) (torusLatticeGen i))
    (fun g d ↦ by
      change (g x • (1 : A)) * d = d * (g x • (1 : A))
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one])
    (fun i l ↦ by
      rw [twistedLeftRegular_torus_isTwistedUnitaryFamily (halt x) i l]
      change _ = (twistedBundlePhase hθ i l x • (1 : A)) * _
      rw [smul_mul_assoc, one_mul, twistedBundlePhase_apply]))).1.2 j

@[simp] theorem eval_weyl (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating)
    (x : X) (k : Fin n → ℤ) :
    eval hθ halt x (weyl hθ halt k : TwistedTorusBundle hθ halt) =
      ((List.ofFn fun j : Fin n ↦
        (twistedLeftRegular (torusCocycle (θ x)) (torusLatticeGen j) ^ k j :
          unitary (TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ x))))).prod :
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ x))) := by
  let u := fun j : Fin n ↦ twistedLeftRegular (torusCocycle (θ x)) (torusLatticeGen j)
  have hlist : ∀ l : List (unitary (TwistedTorusBundle hθ halt)),
      eval hθ halt x (l.prod : TwistedTorusBundle hθ halt) =
        ((l.map (Unitary.mapStarAlgHom (eval hθ halt x))).prod : _) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.prod_cons, Submonoid.coe_mul, map_mul, ih, List.map_cons, List.prod_cons,
        Submonoid.coe_mul]; rfl
  rw [weyl, hlist, List.map_ofFn]
  congr 2
  apply List.ofFn_inj.mpr
  funext j
  apply Subtype.ext
  change eval hθ halt x ((gen hθ halt j ^ k j : unitary _) : _) = (u j ^ k j : unitary _)
  have hmap : Unitary.mapStarAlgHom (eval hθ halt x) (gen hθ halt j) = u j :=
    Subtype.ext (eval_gen hθ halt x j)
  have hz : Unitary.mapStarAlgHom (eval hθ halt x) (gen hθ halt j ^ k j) = u j ^ k j := by
    rw [map_zpow, hmap]
  exact congrArg Subtype.val hz

/-- When `X` is nonempty, `TwistedTorusBundle hθ halt` is nontrivial. -/
instance instNontrivial [Nonempty X] (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating) :
    Nontrivial (TwistedTorusBundle hθ halt) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have h := congrArg (eval hθ halt x) h10
  rw [map_one, map_zero] at h
  exact one_ne_zero h

/-- Every fiber evaluation `eval hθ halt x` is surjective. -/
theorem eval_surjective (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating) (x : X) :
    Function.Surjective (eval hθ halt x) := by
  let A := TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ x))
  let φ := eval hθ halt x
  have hclosed : IsClosed (φ.range : Set A) := φ.isClosed_range
  let vR : Fin n → unitary φ.range := fun j ↦ Unitary.mapStarAlgHom φ.rangeRestrict (gen hθ halt j)
  have hvR : IsTwistedUnitaryFamily (θ x) vR := fun i j ↦ by
    apply Subtype.ext
    change φ (gen hθ halt i : _) * φ (gen hθ halt j : _) =
      Complex.exp (2 * Real.pi * Complex.I * θ x i j) •
        (φ (gen hθ halt j : _) * φ (gen hθ halt i : _))
    rw [eval_gen, eval_gen]
    exact twistedLeftRegular_torus_isTwistedUnitaryFamily (halt x) i j
  obtain ⟨ψ, hψ, _⟩ := twistedGroupCStar_torus_existsUnique_lift (halt x) vR hvR
  have hcomp : (φ.range.subtype).comp ψ = StarAlgHom.id ℂ A := by
    obtain ⟨_, _, hu⟩ := twistedGroupCStar_torus_existsUnique_lift (halt x)
      (fun j ↦ twistedLeftRegular (torusCocycle (θ x)) (torusLatticeGen j))
      (twistedLeftRegular_torus_isTwistedUnitaryFamily (halt x))
    refine (hu ((φ.range.subtype).comp ψ) fun j ↦ ?_).trans
      (hu (StarAlgHom.id ℂ A) fun _ ↦ rfl).symm
    change ((ψ (twistedLeftRegular (torusCocycle (θ x)) (torusLatticeGen j) : A) : φ.range) : A) = _
    rw [hψ j]; exact eval_gen hθ halt x j
  intro a
  have ha : a ∈ φ.range := by
    have hmem : (ψ a : A) ∈ φ.range := (ψ a).2
    rwa [show (ψ a : A) = a from DFunLike.congr_fun hcomp a] at hmem
  exact ha

end TwistedTorusBundle

/-- **Contractible-base ELPW $K_0$-isomorphism theorem**: for any compact contractible space $X$
and continuous alternating family $\theta : X \to \mathrm{Alt}_n(\mathbb{R})$, every fiber
evaluation $\mathrm{ev}_x : C^*(\mathbb{Z}^n \times X, \omega_\theta) \to^{\star}_1
C^*_r(\mathbb{Z}^n, \omega_{\theta(x)})$ induces a group isomorphism on $K_0$. -/
theorem elpw_twistedTorusBundle_k0_bijective_of_contractible {X : Type} [TopologicalSpace X]
    [CompactSpace X] [ContractibleSpace X] {n : ℕ} {θ : X → Matrix (Fin n) (Fin n) ℝ}
    (hθ : Continuous θ) (halt : ∀ x, (θ x).IsAlternating) (x : X) :
    Function.Bijective (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hθ halt x)) := by
  let step := (buildTwistedBundlePack θ hθ halt).fiberStep x
  let MF := step.MF
  let _ : CStarAlgebra MF := step.instMF
  let mev : TwistedTorusBundle hθ halt →⋆ₐ[ℂ] MF := step.mev
  let mevι : ∀ f : C(X, ℂ), mev (TwistedTorusBundle.centerIncl hθ halt f) = f x • (1 : MF) :=
    step.mevι
  let munivF := @step.munivF
  let hK := step.hK
  let A := TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ x))
  let uA := fun j : Fin n ↦ twistedLeftRegular (torusCocycle (θ x)) (torusLatticeGen j)
  let uF : Fin n → unitary MF :=
    fun j ↦ Unitary.mapStarAlgHom mev (TwistedTorusBundle.gen hθ halt j)
  have huF : IsTwistedUnitaryFamily (θ x) uF := fun j l ↦ by
    change mev (TwistedTorusBundle.gen hθ halt j : _) *
        mev (TwistedTorusBundle.gen hθ halt l : _) = _
    rw [← map_mul, TwistedTorusBundle.gen_twist hθ halt j l, map_mul, mevι, map_mul,
      smul_mul_assoc, one_mul, twistedBundlePhase_apply]; rfl
  obtain ⟨Φ, hΦ, _⟩ := twistedGroupCStar_torus_existsUnique_lift (halt x) uF huF
  obtain ⟨Ψ, hΨ, _⟩ := munivF uA (twistedLeftRegular_torus_isTwistedUnitaryFamily (halt x))
  have hΨΦ : Ψ.comp Φ = StarAlgHom.id ℂ A := by
    obtain ⟨_, _, hu⟩ := twistedGroupCStar_torus_existsUnique_lift (halt x) uA
      (twistedLeftRegular_torus_isTwistedUnitaryFamily (halt x))
    refine (hu (Ψ.comp Φ) fun j ↦ ?_).trans (hu (StarAlgHom.id ℂ A) fun _ ↦ rfl).symm
    change Ψ (Φ (uA j : A)) = (uA j : A)
    rw [hΦ j]
    exact hΨ j
  have hΦΨ : Φ.comp Ψ = StarAlgHom.id ℂ MF := by
    obtain ⟨_, _, hu⟩ := munivF uF huF
    refine (hu (Φ.comp Ψ) fun j ↦ ?_).trans (hu (StarAlgHom.id ℂ MF) fun _ ↦ rfl).symm
    change Φ (Ψ (step.mev ((buildTwistedBundlePack θ hθ halt).gen j : _))) = (uF j : MF)
    rw [hΨ j]
    exact hΦ j
  let e : A ≃⋆ₐ[ℂ] MF :=
    { toFun := Φ, invFun := Ψ, left_inv := DFunLike.congr_fun hΨΦ,
      right_inv := DFunLike.congr_fun hΦΨ, map_mul' := Φ.map_mul',
      map_add' := Φ.map_add', map_smul' := map_smul Φ, map_star' := Φ.map_star' }
  have hsq : e.toStarAlgHom.comp (TwistedTorusBundle.eval hθ halt x) = mev := by
    let ιF : C(X, ℂ) →⋆ₐ[ℂ] MF :=
      { toFun := fun f ↦ f x • (1 : MF), map_one' := one_smul ℂ _,
        map_mul' := fun f g ↦ by
          change (f x * g x) • (1 : MF) = (f x • (1 : MF)) * (g x • (1 : MF))
          rw [smul_mul_smul_comm, mul_one],
        map_zero' := zero_smul ℂ _,
        map_add' := fun f g ↦ add_smul (f x) (g x) (1 : MF),
        commutes' := fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm,
        map_star' := fun f ↦ by
          change star (f x) • (1 : MF) = star (f x • (1 : MF))
          rw [star_smul, star_one] }
    have hcentF : ∀ f (a : MF), ιF f * a = a * ιF f := fun f a ↦ by
      change (f x • (1 : MF)) * a = a * (f x • (1 : MF))
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    have hrelF : ∀ j l, (uF j : MF) * (uF l : MF) =
        ιF (twistedBundlePhase hθ j l) * ((uF l : MF) * (uF j : MF)) := fun j l ↦ by
      rw [huF j l]; change _ = (twistedBundlePhase hθ j l x • (1 : MF)) * _
      rw [smul_mul_assoc, one_mul, twistedBundlePhase_apply]
    obtain ⟨_, _, hu⟩ := TwistedTorusBundle.existsUnique_lift hθ halt ιF uF hcentF hrelF
    exact (hu (e.toStarAlgHom.comp (TwistedTorusBundle.eval hθ halt x)) ⟨fun f ↦ by
        change Φ (TwistedTorusBundle.eval hθ halt x (TwistedTorusBundle.centerIncl hθ halt f)) = _
        rw [TwistedTorusBundle.eval_centerIncl, map_smul, map_one]; rfl,
        fun j ↦ by
          change Φ (TwistedTorusBundle.eval hθ halt x (TwistedTorusBundle.gen hθ halt j : _)) = _
          rw [TwistedTorusBundle.eval_gen, hΦ j]⟩).trans
      (hu mev ⟨mevι, fun _ ↦ rfl⟩).symm
  have hnu : Function.Bijective
      (NonUnitalK0.map (TwistedTorusBundle.eval hθ halt x).toNonUnitalStarAlgHom) := by
    have hcomm : (NonUnitalK0.map e.toStarAlgHom.toNonUnitalStarAlgHom : NonUnitalK0 A → _) ∘
          NonUnitalK0.map (TwistedTorusBundle.eval hθ halt x).toNonUnitalStarAlgHom =
        NonUnitalK0.map mev.toNonUnitalStarAlgHom := by
      funext g
      simp only [Function.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp]
      exact DFunLike.congr_fun
        (NonUnitalK0.map_congr (fun b ↦ DFunLike.congr_fun hsq b)) g
    have he : Function.Bijective (NonUnitalK0.map e.toStarAlgHom.toNonUnitalStarAlgHom) :=
      (NonUnitalK0.congr e).bijective
    exact (Function.Bijective.of_comp_iff' he _).mp (hcomm.symm ▸ (hK inferInstance).1)
  exact (NonUnitalK0.map_bijective_iff_orderedK0
    (TwistedTorusBundle.eval hθ halt x).toNonUnitalStarAlgHom).mp hnu

/-- **ELPW $K_0$-isomorphism over any compact interval $[a, b]$** ($a \le b$). -/
theorem elpw_twistedTorusBundle_Icc_k0_bijective {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {θ : Set.Icc a b → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) (r : Set.Icc a b) :
    Function.Bijective (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hθ halt r)) := by
  have _ : ContractibleSpace (Set.Icc a b) :=
    (convex_Icc a b).contractibleSpace (Set.nonempty_Icc.mpr hab)
  exact elpw_twistedTorusBundle_k0_bijective_of_contractible hθ halt r

/-- **Interval $K_0$-basis transfer (`List.TFAE`)** for $C^*(\mathbb{Z}^n \times [a, b],
\omega_\theta)$ ($a \le b$): a family of $K_0$-classes forms a $\mathbb{Z}$-basis of
$K_0(C^*(\mathbb{Z}^n \times [a, b], \omega_\theta))$ if and only if its evaluation forms a
$\mathbb{Z}$-basis at *some* $r \in [a, b]$, if and only if it forms a $\mathbb{Z}$-basis at
*every* $r \in [a, b]$. -/
theorem elpw_twistedTorusBundle_Icc_basis_tfae {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {θ : Set.Icc a b → Matrix (Fin n) (Fin n) ℝ} (hθ : Continuous θ)
    (halt : ∀ r, (θ r).IsAlternating) {ι : Type*}
    (p : ι → StarProjection.OrderedK0 (TwistedTorusBundle hθ halt)) :
    List.TFAE
      [LinearIndependent ℤ p ∧ Submodule.span ℤ (Set.range p) = ⊤,
       ∃ r : Set.Icc a b,
         LinearIndependent ℤ (fun i ↦ StarProjection.OrderedK0.map
           (TwistedTorusBundle.eval hθ halt r) (p i)) ∧
         Submodule.span ℤ (Set.range fun i ↦ StarProjection.OrderedK0.map
           (TwistedTorusBundle.eval hθ halt r) (p i)) = ⊤,
       ∀ r : Set.Icc a b,
         LinearIndependent ℤ (fun i ↦ StarProjection.OrderedK0.map
           (TwistedTorusBundle.eval hθ halt r) (p i)) ∧
         Submodule.span ℤ (Set.range fun i ↦ StarProjection.OrderedK0.map
           (TwistedTorusBundle.eval hθ halt r) (p i)) = ⊤] := by
  have hiff : ∀ r : Set.Icc a b,
      (LinearIndependent ℤ p ∧ Submodule.span ℤ (Set.range p) = ⊤) ↔
        (LinearIndependent ℤ (fun i ↦ StarProjection.OrderedK0.map
            (TwistedTorusBundle.eval hθ halt r) (p i)) ∧
          Submodule.span ℤ (Set.range fun i ↦ StarProjection.OrderedK0.map
            (TwistedTorusBundle.eval hθ halt r) (p i)) = ⊤) := fun r ↦ by
    let e := AddEquiv.ofBijective (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hθ halt r))
      (elpw_twistedTorusBundle_Icc_k0_bijective hab hθ halt r)
    let f : StarProjection.OrderedK0 (TwistedTorusBundle hθ halt) ≃ₗ[ℤ]
        StarProjection.OrderedK0
          (TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (θ r))) :=
      e.toIntLinearEquiv
    have hli : LinearIndependent ℤ (fun i ↦ e (p i)) ↔ LinearIndependent ℤ p :=
      f.toLinearMap.linearIndependent_iff f.ker
    have hspan : Submodule.span ℤ (Set.range fun i ↦ e (p i)) = ⊤ ↔
        Submodule.span ℤ (Set.range p) = ⊤ := by
      have hrange : (Set.range fun i ↦ e (p i)) = f.toLinearMap '' Set.range p := by
        ext x; simp [Set.mem_image, f]
      rw [hrange, ← Submodule.map_span]
      exact ⟨fun h ↦ Submodule.eq_top_iff'.mpr fun x ↦ by
          have hfx : f x ∈ Submodule.map f.toLinearMap (Submodule.span ℤ (Set.range p)) := by
            rw [h]; trivial
          obtain ⟨x', hx', hxx'⟩ := Submodule.mem_map.mp hfx
          exact f.injective hxx' ▸ hx',
        fun h ↦ Submodule.eq_top_iff'.mpr fun y ↦ by
          refine Submodule.mem_map.mpr ⟨f.symm y, ?_, f.apply_symm_apply y⟩; rw [h]; trivial⟩
    exact (and_congr hli hspan).symm
  tfae_have 1 → 3 := fun h r ↦ (hiff r).mp h
  tfae_have 3 → 2 := fun h ↦ ⟨⟨a, Set.left_mem_Icc.mpr hab⟩, h _⟩
  tfae_have 2 → 1 := fun ⟨r, hr⟩ ↦ (hiff r).mpr hr
  tfae_finish

/-- **Square-base ELPW $K_0$-isomorphism**: for any continuous alternating family
$\Theta : [0, 1] \times [0, 1] \to \mathrm{Alt}_n(\mathbb{R})$, every point evaluation
$\mathrm{ev}_{(s, t)}$ induces a group isomorphism on $K_0$. -/
theorem elpw_twistedTorusBundle_square_k0_bijective {n : ℕ}
    {Θ : unitInterval × unitInterval → Matrix (Fin n) (Fin n) ℝ} (hΘ : Continuous Θ)
    (halt : ∀ p, (Θ p).IsAlternating) (p : unitInterval × unitInterval) :
    Function.Bijective (StarProjection.OrderedK0.map (TwistedTorusBundle.eval hΘ halt p)) := by
  have _ : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (Set.nonempty_Icc.mpr zero_le_one)
  exact elpw_twistedTorusBundle_k0_bijective_of_contractible hΘ halt p

end TwistedTorusBundleSection

end CStarAlgebra
