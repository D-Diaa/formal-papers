/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FlagPushPoly
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.LineBundleFiltration
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ProjBundleTaut

/-!
# Flag Bundle Tower and K-Theoretic Pushforward Formula

Starting from a finite locally free sheaf `E₀` of rank `e` on a scheme `X`, this file constructs
the iterated projective bundle tower `Y_m` (`flagStage E₀ m`) with `Y_0 = X` and
`Y_{m+1} = ℙ(E_m)` where `E_{m+1} = ker(p_{m+1}^* E_m ↠ 𝒪_{Y_{m+1}}(1))`, together with:

1. **`LineBundleClass` Euler characteristics and polynomial evaluation**: descending
   `HasFiniteCohom` and `eulerChar` to `LineBundleClass`, defining `evalPolyEulerTwist` and
   `evalPolyEuler` on `MvPolynomial σ ℤ`.
2. **Kernel-chain symmetric-power Euler characteristics**: on a fixed scheme `Y`, expressing
   `χ(Y, G ⊗ Sym^r E_m)` in terms of `symKernPoly e f m r` via `SymmetricEuler`.
3. **Flag-bundle pushforward theorem**: proving inductively for all `m` with `∀ j < m, j + 2 ≤ e`
   that all monomial line bundles on `Y_m` have finite cohomology, and
   `evalPolyEuler k Y_p (flagStageVal E₀ M N p) P =`
   `evalPolyEuler k X (baseFlagVal M N) (flagPushIter e f p P)`.

## Main declarations

* `HasFiniteCohomClass`, `eulerCharClass`, `monomialClass`, `evalPolyEulerTwist`, `evalPolyEuler`.
* `shortExact_pullback_of_invertible_right`, `hasFiniteCohom_and_eulerChar_symPow_filtration`,
  `hasFiniteCohom_and_eulerChar_symPow_kernelChain`.
* `FlagStage`, `flagStage`, `stepProj`, `rank_flagStage_kernel`, `flagKernelChain`,
  `flagKernelChainZeroIso`, `flagKernelChain_shortExact`.
* `baseFlagVal`, `flagStageVal`, `hasFiniteCohom_flagStage`, `evalFlagEuler_step`,
  `evalFlagEuler_iter`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerCohom
open AlgebraicGeometry.BrillNoetherModuli.FlagPushPoly
open AlgebraicGeometry.BrillNoetherModuli.KoszulComplex
open AlgebraicGeometry.BrillNoetherModuli.LineBundleFiltration
open AlgebraicGeometry.BrillNoetherModuli.SymmetricFiltration
open AlgebraicGeometry.BrillNoetherModuli.SymmetricEuler
open AlgebraicGeometry.BrillNoetherModuli.ProjBundlePush
open AlgebraicGeometry.BrillNoetherModuli.ProjBundleTaut
open scoped BigOperators

namespace AlgebraicGeometry.BrillNoetherModuli.FlagBundleTower

universe u

section LineBundleClassEuler

variable (k : Type u) [Field k]

/-- `HasFiniteCohom` descended to `LineBundleClass X`. -/
def HasFiniteCohomClass (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    LineBundleClass X → Prop :=
  LineBundleClass.lift (fun L : InvertibleSheaf X ↦ HasFiniteCohom k X L.obj)
    (fun _ _ ⟨e⟩ ↦ propext (hasFiniteCohom_congr k e))

/-- `HasFiniteCohomClass` on `LineBundleClass.mk L` agrees with `HasFiniteCohom` on `L.obj`. -/
@[simp]
lemma hasFiniteCohomClass_mk {X : Scheme.{u}} [X.Over (Spec (.of k))] (L : InvertibleSheaf X) :
    HasFiniteCohomClass k X (LineBundleClass.mk L) ↔ HasFiniteCohom k X L.obj := by
  dsimp only [HasFiniteCohomClass]
  rw [LineBundleClass.lift_mk]

/-- `eulerChar` descended to `LineBundleClass X`. -/
def eulerCharClass (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    LineBundleClass X → ℤ :=
  LineBundleClass.lift (fun L : InvertibleSheaf X ↦ eulerChar k X L.obj)
    (fun _ _ ⟨e⟩ ↦ eulerChar_congr k e)

/-- `eulerCharClass` on `LineBundleClass.mk L` equals `eulerChar` of `L.obj`. -/
@[simp]
lemma eulerCharClass_mk {X : Scheme.{u}} [X.Over (Spec (.of k))] (L : InvertibleSheaf X) :
    eulerCharClass k X (LineBundleClass.mk L) = eulerChar k X L.obj :=
  LineBundleClass.lift_mk L

/-- Finite cohomology of a tensor product of invertible sheaves via `HasFiniteCohomClass`. -/
lemma hasFiniteCohom_tensor_iff_class {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L₁ L₂ : InvertibleSheaf X) :
    HasFiniteCohom k X (L₁.obj ⊗ L₂.obj) ↔
      HasFiniteCohomClass k X (LineBundleClass.mk L₁ * LineBundleClass.mk L₂) := by
  rw [← LineBundleClass.mk_tensorProduct, hasFiniteCohomClass_mk]
  exact hasFiniteCohom_congr k (InvertibleSheaf.tensorProductObjIso L₁ L₂).symm

/-- Euler characteristic of a tensor product of invertible sheaves via `eulerCharClass`. -/
lemma eulerChar_tensor_eq_class {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L₁ L₂ : InvertibleSheaf X) :
    eulerChar k X (L₁.obj ⊗ L₂.obj) =
      eulerCharClass k X (LineBundleClass.mk L₁ * LineBundleClass.mk L₂) := by
  rw [← LineBundleClass.mk_tensorProduct, eulerCharClass_mk]
  exact eulerChar_congr k (InvertibleSheaf.tensorProductObjIso L₁ L₂).symm

/-- The `LineBundleClass` of the `d`-fold tensor power of `L` equals
`(LineBundleClass.mk L) ^ d`. -/
lemma mk_tensorPow {Y : Scheme.{u}} (L : InvertibleSheaf Y) :
    ∀ d : ℕ, LineBundleClass.mk ⟨tensorPow L.obj d, isInvertible_tensorPow L d⟩ =
      (LineBundleClass.mk L) ^ d
  | 0 => by
    rw [pow_zero, LineBundleClass.mk_eq_one_iff]
    exact ⟨eqToIso (tensorPow_zero L.obj)⟩
  | d + 1 => by
    rw [pow_succ, ← mk_tensorPow L d, ← LineBundleClass.mk_tensorProduct,
      LineBundleClass.mk_eq_mk_iff]
    exact ⟨eqToIso (tensorPow_succ L.obj d) ≪≫ (InvertibleSheaf.tensorProductObjIso
      ⟨tensorPow L.obj d, isInvertible_tensorPow L d⟩ L).symm⟩

/-- The `LineBundleClass` of `tensorFinset L I` equals `∏ i ∈ I, LineBundleClass.mk (L i)`. -/
lemma mk_tensorFinset {Y : Scheme.{u}} :
    ∀ {n : ℕ} (L : Fin n → InvertibleSheaf Y) (I : Finset (Fin n)),
      LineBundleClass.mk ⟨tensorFinset L I, isInvertible_tensorFinset L I⟩ =
        ∏ i ∈ I, LineBundleClass.mk (L i)
  | 0, L, I => by
    have hI : I = ∅ := Subsingleton.elim _ _
    subst hI
    rw [Finset.prod_empty, LineBundleClass.mk_eq_one_iff]
    exact ⟨Iso.refl _⟩
  | n + 1, L, I => by
    let I' := I.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
    have hprev := mk_tensorFinset (fun i ↦ L i.castSucc) I'
    have hprod_map : ∏ i ∈ I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩,
        LineBundleClass.mk (L i) = ∏ i ∈ I', LineBundleClass.mk (L i.castSucc) := by
      rw [Finset.prod_map]
      rfl
    by_cases hlast : Fin.last n ∈ I
    · have hI : I = insert (Fin.last n) (I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hlast]
        · intro j; simp [I', Fin.castSucc_ne_last]
      have hnot : Fin.last n ∉ I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
        simp [Fin.castSucc_ne_last]
      have htf : tensorFinset L I =
          tensorFinset (fun i ↦ L i.castSucc) I' ⊗ (L (Fin.last n)).obj :=
        ite_eq_left_iff.mpr (fun h ↦ absurd hlast h)
      have hmk : LineBundleClass.mk ⟨tensorFinset L I, isInvertible_tensorFinset L I⟩ =
          LineBundleClass.mk ⟨tensorFinset (fun i ↦ L i.castSucc) I',
            isInvertible_tensorFinset _ _⟩ * LineBundleClass.mk (L (Fin.last n)) := by
        rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.mk_eq_mk_iff]
        let A : InvertibleSheaf Y :=
          ⟨tensorFinset (fun i ↦ L i.castSucc) I', isInvertible_tensorFinset _ _⟩
        exact ⟨eqToIso htf ≪≫ (InvertibleSheaf.tensorProductObjIso A (L (Fin.last n))).symm⟩
      rw [hmk, hprev, hI, Finset.prod_insert hnot, hprod_map, mul_comm]
    · have hI : I = I'.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hlast, Fin.castSucc_ne_last]
        · intro j; simp [I']
      have htf : tensorFinset L I = tensorFinset (fun i ↦ L i.castSucc) I' :=
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlast)
      have hmk : LineBundleClass.mk ⟨tensorFinset L I, isInvertible_tensorFinset L I⟩ =
          LineBundleClass.mk ⟨tensorFinset (fun i ↦ L i.castSucc) I',
            isInvertible_tensorFinset _ _⟩ := by
        rw [LineBundleClass.mk_eq_mk_iff]
        exact ⟨eqToIso htf⟩
      rw [hmk, hprev, hI, hprod_map]

/-- Evaluate an exponent vector `d : σ →₀ ℕ` as a product of powers in `LineBundleClass Y`. -/
def monomialClass {Y : Scheme.{u}} {σ : Type*} (val : σ → LineBundleClass Y)
    (d : σ →₀ ℕ) : LineBundleClass Y :=
  d.prod fun v n ↦ val v ^ n

/-- Evaluating `monomialClass` at the zero exponent vector gives `1`. -/
@[simp]
lemma monomialClass_zero {Y : Scheme.{u}} {σ : Type*} (val : σ → LineBundleClass Y) :
    monomialClass val 0 = 1 :=
  Finsupp.prod_zero_index

/-- `monomialClass` converts addition of exponent vectors into multiplication in
`LineBundleClass`. -/
lemma monomialClass_add {Y : Scheme.{u}} {σ : Type*} (val : σ → LineBundleClass Y)
    (d₁ d₂ : σ →₀ ℕ) :
    monomialClass val (d₁ + d₂) = monomialClass val d₁ * monomialClass val d₂ :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

/-- Evaluating `monomialClass` at `Finsupp.single v n` gives `val v ^ n`. -/
@[simp]
lemma monomialClass_single {Y : Scheme.{u}} {σ : Type*} (val : σ → LineBundleClass Y)
    (v : σ) (n : ℕ) :
    monomialClass val (Finsupp.single v n) = val v ^ n :=
  Finsupp.prod_single_index (pow_zero _)

/-- `LineBundleClass.pullbackHom` commutes with `monomialClass`. -/
lemma pullbackHom_monomialClass {Y Z : Scheme.{u}} (f : Z ⟶ Y) {σ : Type*}
    (val : σ → LineBundleClass Y) (d : σ →₀ ℕ) :
    LineBundleClass.pullbackHom f (monomialClass val d) =
      monomialClass (fun v ↦ LineBundleClass.pullbackHom f (val v)) d := by
  dsimp only [monomialClass]
  rw [map_finsuppProd]
  exact Finsupp.prod_congr fun v _ ↦ map_pow (LineBundleClass.pullbackHom f) (val v) (d v)

/-- Twisted Euler-characteristic evaluation of multivariate polynomials:
`P ↦ ∑ d, P.coeff d * χ(c * val^d)`. -/
def evalPolyEulerTwist (X : Scheme.{u}) [X.Over (Spec (.of k))] {σ : Type*}
    (val : σ → LineBundleClass X) (c : LineBundleClass X) :
    MvPolynomial σ ℤ →ₗ[ℤ] ℤ where
  toFun P := ∑ d ∈ P.support, P.coeff d * eulerCharClass k X (c * monomialClass val d)
  map_add' P Q := by
    classical
    have hP : ∑ d ∈ P.support, P.coeff d * eulerCharClass k X (c * monomialClass val d) =
        ∑ d ∈ P.support ∪ Q.support, P.coeff d * eulerCharClass k X (c * monomialClass val d) :=
      Finset.sum_subset Finset.subset_union_left fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
    have hQ : ∑ d ∈ Q.support, Q.coeff d * eulerCharClass k X (c * monomialClass val d) =
        ∑ d ∈ P.support ∪ Q.support, Q.coeff d * eulerCharClass k X (c * monomialClass val d) :=
      Finset.sum_subset Finset.subset_union_right fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
    have hPQ : ∑ d ∈ (P + Q).support,
          (P + Q).coeff d * eulerCharClass k X (c * monomialClass val d) =
        ∑ d ∈ P.support ∪ Q.support,
          (P + Q).coeff d * eulerCharClass k X (c * monomialClass val d) :=
      Finset.sum_subset MvPolynomial.support_add fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
    rw [hPQ, hP, hQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hadd : (P + Q).coeff d = P.coeff d + Q.coeff d :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add P Q) d
    rw [hadd, add_mul]
  map_smul' a P := by
    classical
    simp only [RingHom.id_apply, smul_eq_mul]
    have haP : ∑ d ∈ (a • P).support,
          (a • P).coeff d * eulerCharClass k X (c * monomialClass val d) =
        ∑ d ∈ P.support, (a • P).coeff d * eulerCharClass k X (c * monomialClass val d) :=
      Finset.sum_subset (fun d hd ↦ by
          rw [MvPolynomial.mem_support_iff] at hd ⊢
          intro h0
          apply hd
          rw [MvPolynomial.coeff_smul, h0, smul_zero])
        fun d _ hd ↦ by rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
    rw [haP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

/-- Untwisted Euler-characteristic evaluation `P ↦ ∑ d, P.coeff d * χ(val^d)`. -/
def evalPolyEuler (X : Scheme.{u}) [X.Over (Spec (.of k))] {σ : Type*}
    (val : σ → LineBundleClass X) : MvPolynomial σ ℤ →ₗ[ℤ] ℤ :=
  evalPolyEulerTwist k X val 1

/-- `evalPolyEulerTwist` with trivial twist `1` equals `evalPolyEuler`. -/
@[simp]
lemma evalPolyEulerTwist_one_eq (X : Scheme.{u}) [X.Over (Spec (.of k))] {σ : Type*}
    (val : σ → LineBundleClass X) (P : MvPolynomial σ ℤ) :
    evalPolyEulerTwist k X val 1 P = evalPolyEuler k X val P := by
  rfl

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Evaluation of `evalPolyEulerTwist` on a single monomial `MvPolynomial.monomial d a`. -/
lemma evalPolyEulerTwist_monomial {σ : Type*} (val : σ → LineBundleClass X)
    (c : LineBundleClass X) (d : σ →₀ ℕ) (a : ℤ) :
    evalPolyEulerTwist k X val c (MvPolynomial.monomial d a) =
      a * eulerCharClass k X (c * monomialClass val d) := by
  classical
  by_cases ha : a = 0
  · subst ha
    simp
  · change ∑ x ∈ (MvPolynomial.monomial d a).support,
        (MvPolynomial.monomial d a).coeff x * eulerCharClass k X (c * monomialClass val x) = _
    rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h ha),
      Finset.sum_singleton, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Evaluation of `evalPolyEuler` on a single monomial `MvPolynomial.monomial d a`. -/
lemma evalPolyEuler_monomial {σ : Type*} (val : σ → LineBundleClass X)
    (d : σ →₀ ℕ) (a : ℤ) :
    evalPolyEuler k X val (MvPolynomial.monomial d a) =
      a * eulerCharClass k X (monomialClass val d) := by
  rw [← evalPolyEulerTwist_one_eq, evalPolyEulerTwist_monomial, one_mul]

/-- Evaluating `evalPolyEulerTwist` at the constant polynomial `1` gives `eulerCharClass` of the
twist. -/
lemma evalPolyEulerTwist_one {σ : Type*} (val : σ → LineBundleClass X)
    (c : LineBundleClass X) :
    evalPolyEulerTwist k X val c 1 = eulerCharClass k X c := by
  have h1 : (1 : MvPolynomial σ ℤ) = MvPolynomial.monomial 0 1 := rfl
  rw [h1, evalPolyEulerTwist_monomial, monomialClass_zero, mul_one, one_mul]

/-- Twisting `evalPolyEulerTwist` by `monomialClass val d` multiplies the polynomial by
`MvPolynomial.monomial d 1`. -/
lemma evalPolyEulerTwist_mul_monomial {σ : Type*} (val : σ → LineBundleClass X)
    (c : LineBundleClass X) (d : σ →₀ ℕ) (P : MvPolynomial σ ℤ) :
    evalPolyEulerTwist k X val (c * monomialClass val d) P =
      evalPolyEulerTwist k X val c (MvPolynomial.monomial d 1 * P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d' a =>
    rw [MvPolynomial.monomial_mul_monomial, one_mul, evalPolyEulerTwist_monomial,
      evalPolyEulerTwist_monomial, monomialClass_add, mul_assoc]
  | add P Q hP hQ =>
    rw [mul_add, map_add, map_add, hP, hQ]

/-- Twisting `evalPolyEulerTwist` by `val v ^ n` multiplies the polynomial by `X v ^ n`. -/
lemma evalPolyEulerTwist_mul_val_pow {σ : Type*} (val : σ → LineBundleClass X)
    (c : LineBundleClass X) (v : σ) (n : ℕ) (P : MvPolynomial σ ℤ) :
    evalPolyEulerTwist k X val (c * val v ^ n) P =
      evalPolyEulerTwist k X val c (MvPolynomial.X v ^ n * P) := by
  have hX : (MvPolynomial.X v : MvPolynomial σ ℤ) ^ n =
      MvPolynomial.monomial (Finsupp.single v n) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [← monomialClass_single val v n, evalPolyEulerTwist_mul_monomial, ← hX]

/-- Twisting `evalPolyEulerTwist` by `val v` multiplies the polynomial by `X v`. -/
lemma evalPolyEulerTwist_mul_val {σ : Type*} (val : σ → LineBundleClass X)
    (c : LineBundleClass X) (v : σ) (P : MvPolynomial σ ℤ) :
    evalPolyEulerTwist k X val (c * val v) P =
      evalPolyEulerTwist k X val c (MvPolynomial.X v * P) := by
  simpa only [pow_one] using evalPolyEulerTwist_mul_val_pow k val c v 1 P

end LineBundleClassEuler

section PullbackShortExact

private lemma pullback_map_add' {X Y : Scheme.{u}} (f : Y ⟶ X) {M N : X.Modules}
    (α β : M ⟶ N) :
    (Scheme.Modules.pullback f).map (α + β) =
      (Scheme.Modules.pullback f).map α + (Scheme.Modules.pullback f).map β := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv M _).injective
  simp only [Adjunction.homEquiv_unit]
  have hadd : (Scheme.Modules.pushforward f).map
      ((Scheme.Modules.pullback f).map α + (Scheme.Modules.pullback f).map β) =
      (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map α) +
        (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map β) := rfl
  have hnat (h : M ⟶ N) : adj.unit.app M ≫
      (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map h) =
      h ≫ adj.unit.app N := (adj.unit.naturality h).symm
  rw [hadd, Preadditive.comp_add, hnat (α + β), hnat α, hnat β, Preadditive.add_comp]

private lemma pullback_map_zero' {X Y : Scheme.{u}} (f : Y ⟶ X) {M N : X.Modules} :
    (Scheme.Modules.pullback f).map (0 : M ⟶ N) = 0 := by
  have h := pullback_map_add' f (0 : M ⟶ N) 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma splitting_map_pullback' {X Y : Scheme.{u}} (f : Y ⟶ X)
    {T : ShortComplex X.Modules} (sp : ShortComplex.Splitting T) :
    Nonempty (ShortComplex.Splitting (ShortComplex.mk ((Scheme.Modules.pullback f).map T.f)
      ((Scheme.Modules.pullback f).map T.g)
      (by rw [← Functor.map_comp, T.zero, pullback_map_zero']))) :=
  ⟨{ r := (Scheme.Modules.pullback f).map sp.r
     s := (Scheme.Modules.pullback f).map sp.s
     f_r := ((Scheme.Modules.pullback f).map_comp T.f sp.r).symm.trans
       ((congrArg (Scheme.Modules.pullback f).map sp.f_r).trans
         ((Scheme.Modules.pullback f).map_id T.X₁))
     s_g := ((Scheme.Modules.pullback f).map_comp sp.s T.g).symm.trans
       ((congrArg (Scheme.Modules.pullback f).map sp.s_g).trans
         ((Scheme.Modules.pullback f).map_id T.X₃))
     id := (congrArg₂ (· + ·)
       ((Scheme.Modules.pullback f).map_comp sp.r T.f).symm
       ((Scheme.Modules.pullback f).map_comp T.g sp.s).symm).trans
       ((pullback_map_add' f _ _).symm.trans
         ((congrArg (Scheme.Modules.pullback f).map sp.id).trans
           ((Scheme.Modules.pullback f).map_id T.X₂))) }⟩

/-- Pullback along any scheme morphism preserves exactness of a short exact sequence whose
right term is invertible and whose middle term is quasicoherent. -/
theorem shortExact_pullback_of_invertible_right {X Y : Scheme.{u}} (f : Y ⟶ X)
    {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₂.IsQuasicoherent]
    (L : InvertibleSheaf X) (h3 : S.X₃ = L.obj) :
    (ShortComplex.mk ((Scheme.Modules.pullback f).map S.f) ((Scheme.Modules.pullback f).map S.g)
      (by rw [← Functor.map_comp, S.zero, pullback_map_zero'])).ShortExact := by
  let S' : ShortComplex Y.Modules := ShortComplex.mk
    ((Scheme.Modules.pullback f).map S.f) ((Scheme.Modules.pullback f).map S.g)
    (by rw [← Functor.map_comp, S.zero, pullback_map_zero'])
  have hL3 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃ := h3.symm ▸ L.property
  choose U hU _ _ hsp using exists_affineOpen_splitting hS hL3
  let V (x : X) : Y.Opens := f ⁻¹ᵁ U x
  have hcov : iSup V = ⊤ := top_unique fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨f y, hU (f y)⟩
  rw [shortExact_iff_of_iSup_eq_top V hcov]
  intro x
  let e := Scheme.Modules.restrictPullbackIso f (U x) (V x) le_rfl
  let fU := f.resLE (U x) (V x) le_rfl
  let Tloc : ShortComplex (V x : Scheme).Modules := ShortComplex.mk
    ((Scheme.Modules.pullback fU).map ((restrictFunctor (U x).ι).map S.f))
    ((Scheme.Modules.pullback fU).map ((restrictFunctor (U x).ι).map S.g))
    (by rw [← Functor.map_comp, ← Functor.map_comp, S.zero, Functor.map_zero, pullback_map_zero'])
  have hTloc : Tloc.ShortExact := (splitting_map_pullback' fU (hsp x).some).some.shortExact
  let iso : Tloc ≅ S'.map (restrictFunctor (V x).ι) :=
    ShortComplex.isoMk (e.app S.X₁).symm (e.app S.X₂).symm (e.app S.X₃).symm
      (e.inv.naturality S.f).symm (e.inv.naturality S.g).symm
  exact ShortComplex.shortExact_of_iso iso hTloc

end PullbackShortExact

section KernelChainEuler

variable (k : Type u) [Field k]

private lemma isZero_symPow_succ_of_isZero {Y : Scheme.{u}} {E : Y.Modules}
    (hE : IsZero E) (r : ℕ) : IsZero ((symPow Y (r + 1)).obj E) := by
  have h1 : IsZero ((_root_.SheafOfModules.symmetricPower Y.sheaf 1).obj E) :=
    hE.of_iso ((_root_.SheafOfModules.symmetricPowerOneIso Y.sheaf).app E)
  have hT : IsZero ((_root_.SheafOfModules.symmetricPower Y.sheaf 1).obj E ⊗
      (_root_.SheafOfModules.symmetricPower Y.sheaf r).obj E) := (tensorRight _).map_isZero h1
  have hEpi : Epi (_root_.SheafOfModules.symmetricPowerMul (R := Y.sheaf) E 1 r) :=
    _root_.SheafOfModules.epi_symmetricPowerMul E 1 r
  have h1r : IsZero ((_root_.SheafOfModules.symmetricPower Y.sheaf (1 + r)).obj E) := by
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_epi (_root_.SheafOfModules.symmetricPowerMul (R := Y.sheaf) E 1 r)).mp
      (hT.eq_of_src _ _)
  exact (h1r.of_iso (symPowIso (1 + r) E)).of_iso (eqToIso (by rw [Nat.add_comm]))

/-- Symmetric-power finite cohomology and Euler characteristic for a line-bundle-filtered bundle. -/
theorem hasFiniteCohom_and_eulerChar_symPow_filtration
    (Y : Scheme.{u}) [Y.Over (Spec (.of k))] {σ : Type*} (val : σ → LineBundleClass Y)
    {n : ℕ} {E : Y.Modules} {L : Fin n → InvertibleSheaf Y}
    (hE : HasLineBundleFiltration Y n E L) (vL : Fin n → σ)
    (hvL : ∀ j : Fin n, val (vL j) = LineBundleClass.mk (L j))
    (G : InvertibleSheaf Y)
    (hfin : ∀ d : σ →₀ ℕ,
      HasFiniteCohomClass k Y (LineBundleClass.mk G * monomialClass val d)) :
    ∀ r : ℕ,
      HasFiniteCohom k Y (G.obj ⊗ (symPow Y r).obj E) ∧
        eulerChar k Y (G.obj ⊗ (symPow Y r).obj E) =
          evalPolyEulerTwist k Y val (LineBundleClass.mk G)
            (PowerSeries.coeff r (∏ j : Fin n, geomSeries (MvPolynomial.X (vL j)))) := by
  induction hE generalizing G with
  | @zero E h0 L =>
    intro r
    cases r with
    | zero =>
      have e : G.obj ⊗ (symPow Y 0).obj E ≅ G.obj :=
        (Iso.refl G.obj ⊗ᵢ symPowZeroIso Y E) ≪≫ ρ_ G.obj
      have hG : HasFiniteCohom k Y G.obj := by
        have h := hfin 0
        rwa [monomialClass_zero, mul_one, hasFiniteCohomClass_mk] at h
      refine ⟨(hasFiniteCohom_congr k e).mpr hG, ?_⟩
      rw [eulerChar_congr k e, Fin.prod_univ_zero, PowerSeries.coeff_zero_one,
        evalPolyEulerTwist_one, eulerCharClass_mk]
    | succ r =>
      have hz : IsZero (G.obj ⊗ (symPow Y (r + 1)).obj E) :=
        (tensorLeft G.obj).map_isZero (isZero_symPow_succ_of_isZero h0 r)
      refine ⟨hasFiniteCohom_of_isZero k hz, ?_⟩
      rw [eulerChar_of_isZero k hz, Fin.prod_univ_zero, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero r)), map_zero]
  | @succ n A E L hA hQ S hS h1 h2 h3 ih =>
    subst h1 h2
    have : S.X₂.IsQuasicoherent := hQ
    let Llast := L (Fin.last n)
    intro r
    have hfinStep : ∀ j ≤ r,
        HasFiniteCohom k Y (G.obj ⊗ ((symPow Y j).obj S.X₁ ⊗ tensorPow Llast.obj (r - j))) ∧
        eulerChar k Y (G.obj ⊗ ((symPow Y j).obj S.X₁ ⊗ tensorPow Llast.obj (r - j))) =
          evalPolyEulerTwist k Y val (LineBundleClass.mk G)
            (MvPolynomial.X (vL (Fin.last n)) ^ (r - j) *
              PowerSeries.coeff j
                (∏ i : Fin n, geomSeries (MvPolynomial.X (vL i.castSucc)))) := by
      intro j _
      let Lpow : InvertibleSheaf Y := ⟨tensorPow Llast.obj (r - j), isInvertible_tensorPow _ _⟩
      let Gj : InvertibleSheaf Y := InvertibleSheaf.tensorProduct G Lpow
      have hmkGj : LineBundleClass.mk Gj =
          LineBundleClass.mk G * val (vL (Fin.last n)) ^ (r - j) := by
        rw [LineBundleClass.mk_tensorProduct, mk_tensorPow, hvL]
      have hfinGj : ∀ d : σ →₀ ℕ,
          HasFiniteCohomClass k Y (LineBundleClass.mk Gj * monomialClass val d) := by
        intro d
        rw [hmkGj, mul_assoc, ← monomialClass_single val (vL (Fin.last n)) (r - j),
          ← monomialClass_add]
        exact hfin _
      have hIH := ih (fun i ↦ vL i.castSucc) (fun i ↦ hvL i.castSucc) Gj hfinGj j
      let eSw : G.obj ⊗ ((symPow Y j).obj S.X₁ ⊗ tensorPow Llast.obj (r - j)) ≅
          Gj.obj ⊗ (symPow Y j).obj S.X₁ :=
        (Iso.refl G.obj ⊗ᵢ β_ _ _) ≪≫ (α_ G.obj Lpow.obj _).symm ≪≫
          ((InvertibleSheaf.tensorProductObjIso G Lpow).symm ⊗ᵢ Iso.refl _)
      refine ⟨(hasFiniteCohom_congr k eSw).mpr hIH.1, ?_⟩
      rw [eulerChar_congr k eSw, hIH.2, hmkGj, evalPolyEulerTwist_mul_val_pow]
    have hext := hasFiniteCohom_and_eulerChar_symPower_extension k Y hS Llast h3 G.obj r
      (fun j hj ↦ (hfinStep j hj).1)
    refine ⟨hext.1, ?_⟩
    rw [hext.2, Fin.prod_univ_castSucc, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [(hfinStep j hjr).2, coeff_geomSeries, mul_comm]

/-- Symmetric-power finite cohomology and Euler characteristic along a chain of kernel bundles
on a fixed scheme `Y`. -/
theorem hasFiniteCohom_and_eulerChar_symPow_kernelChain
    (Y : Scheme.{u}) [Y.Over (Spec (.of k))] {e f m : ℕ}
    (M' : Fin e → InvertibleSheaf Y)
    (T' : Fin m → InvertibleSheaf Y)
    (K : Fin (m + 1) → FiniteLocallyFreeSheaf Y)
    (hK0 : HasLineBundleFiltration Y e (K 0).obj M')
    (hStep : ∀ j : Fin m, ∃ S : ShortComplex Y.Modules,
      S.ShortExact ∧ S.X₁ = (K j.succ).obj ∧ S.X₂ = (K j.castSucc).obj ∧ S.X₃ = (T' j).obj)
    (val : FlagVar e f m → LineBundleClass Y)
    (hvalE : ∀ j : Fin e, val (.eVar j) = LineBundleClass.mk (M' j))
    (hvalT : ∀ i : Fin m, val (.tVar i) = LineBundleClass.mk (T' i))
    (hfin : ∀ d : FlagVar e f m →₀ ℕ, HasFiniteCohomClass k Y (monomialClass val d)) :
    ∀ (i : ℕ) (hi : i ≤ m) (d₀ : FlagVar e f m →₀ ℕ) (G : InvertibleSheaf Y),
      LineBundleClass.mk G = monomialClass val d₀ →
      ∀ r : ℕ,
        HasFiniteCohom k Y (G.obj ⊗ (symPow Y r).obj (K ⟨i, Nat.lt_succ_of_le hi⟩).obj) ∧
          eulerChar k Y (G.obj ⊗ (symPow Y r).obj (K ⟨i, Nat.lt_succ_of_le hi⟩).obj) =
            evalPolyEuler k Y val (MvPolynomial.monomial d₀ 1 *
              PowerSeries.coeff r
                ((∏ t : Fin i, (1 - PowerSeries.C
                    (varT e f m ⟨t.1, Nat.lt_of_lt_of_le t.2 hi⟩) * PowerSeries.X)) *
                  ∏ j : Fin e, geomSeries (varE e f m j))) := by
  intro i
  induction i with
  | zero =>
    intro _ d₀ G hG r
    have hfinG : ∀ d : FlagVar e f m →₀ ℕ,
        HasFiniteCohomClass k Y (LineBundleClass.mk G * monomialClass val d) := by
      intro d
      rw [hG, ← monomialClass_add]
      exact hfin (d₀ + d)
    have h0 := hasFiniteCohom_and_eulerChar_symPow_filtration k Y val hK0
      (fun j ↦ .eVar j) hvalE G hfinG r
    have h0idx : (⟨0, Nat.lt_succ_of_le (Nat.zero_le m)⟩ : Fin (m + 1)) = 0 := rfl
    refine ⟨h0idx ▸ h0.1, ?_⟩
    rw [h0idx, h0.2, Fin.prod_univ_zero, one_mul, hG]
    simpa only [one_mul, varE_def, evalPolyEulerTwist_one_eq] using
      evalPolyEulerTwist_mul_monomial k val 1 d₀
        (PowerSeries.coeff r (∏ j : Fin e, geomSeries (varE e f m j)))
  | succ i ihi =>
    intro hi d₀ G hG r
    let jIdx : Fin m := ⟨i, Nat.lt_of_succ_le hi⟩
    obtain ⟨S, hS, hS1, hS2, hS3⟩ := hStep jIdx
    have hQ : S.X₂.IsQuasicoherent := by
      rw [hS2]
      let F : _root_.SheafOfModules Y.ringCatSheaf := (K jIdx.castSucc).obj
      have : F.IsLocallyFree := (K jIdx.castSucc).property.1
      exact inferInstanceAs F.IsQuasicoherent
    have hfinB : ∀ s ≤ r,
        HasFiniteCohom k Y (G.obj ⊗ ((symPow Y s).obj S.X₂ ⊗ tensorPow (T' jIdx).obj (r - s))) := by
      intro s _
      let Tpow : InvertibleSheaf Y :=
        ⟨tensorPow (T' jIdx).obj (r - s), isInvertible_tensorPow _ _⟩
      let Gs : InvertibleSheaf Y := InvertibleSheaf.tensorProduct G Tpow
      have hmkGs : LineBundleClass.mk Gs =
          monomialClass val (d₀ + Finsupp.single (.tVar jIdx) (r - s)) := by
        rw [LineBundleClass.mk_tensorProduct, hG, mk_tensorPow, ← hvalT jIdx,
          monomialClass_add, monomialClass_single]
      have hIHs := (ihi (Nat.le_of_succ_le hi) (d₀ + Finsupp.single (.tVar jIdx) (r - s))
        Gs hmkGs s).1
      let eSw : G.obj ⊗ ((symPow Y s).obj S.X₂ ⊗ tensorPow (T' jIdx).obj (r - s)) ≅
          Gs.obj ⊗ (symPow Y s).obj (K ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩).obj :=
        (Iso.refl G.obj ⊗ᵢ β_ _ _) ≪≫ (α_ G.obj Tpow.obj _).symm ≪≫
          ((InvertibleSheaf.tensorProductObjIso G Tpow).symm ⊗ᵢ eqToIso (by rw [hS2]; rfl))
      exact (hasFiniteCohom_congr k eSw).mpr hIHs
    have hker := hasFiniteCohom_and_eulerChar_symPower_kernel k Y hS (T' jIdx) hS3 r G.obj hfinB
    have hKsucc : S.X₁ = (K ⟨i + 1, Nat.lt_succ_of_le hi⟩).obj := hS1
    refine ⟨hKsucc ▸ hker.1, ?_⟩
    let Fprev : PowerSeries (MvPolynomial (FlagVar e f m) ℤ) :=
      (∏ t : Fin i, (1 - PowerSeries.C
          (varT e f m ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.le_of_succ_le hi)⟩) * PowerSeries.X)) *
        ∏ j : Fin e, geomSeries (varE e f m j)
    have hFsucc :
        (∏ t : Fin (i + 1), (1 - PowerSeries.C
            (varT e f m ⟨t.1, Nat.lt_of_lt_of_le t.2 hi⟩) * PowerSeries.X)) *
          ∏ j : Fin e, geomSeries (varE e f m j) =
        (1 - PowerSeries.C (varT e f m jIdx) * PowerSeries.X) * Fprev := by
      rw [Fin.prod_univ_castSucc, mul_comm _ (1 - PowerSeries.C _ * PowerSeries.X), mul_assoc]
      rfl
    rw [hFsucc]
    cases r with
    | zero =>
      have e0 : G.obj ⊗ (symPow Y 0).obj (K ⟨i + 1, Nat.lt_succ_of_le hi⟩).obj ≅ G.obj :=
        (Iso.refl G.obj ⊗ᵢ symPowZeroIso Y _) ≪≫ ρ_ G.obj
      have hcoeff0 : PowerSeries.coeff 0
          ((1 - PowerSeries.C (varT e f m jIdx) * PowerSeries.X) * Fprev) = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one, map_mul,
          PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_mul, map_mul, map_prod, map_prod]
        have h1 : ∀ t : Fin i, PowerSeries.constantCoeff
            (1 - PowerSeries.C (varT e f m ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.le_of_succ_le hi)⟩) *
              PowerSeries.X) = 1 := fun t ↦ by simp
        have h2 : ∀ j : Fin e, PowerSeries.constantCoeff (geomSeries (varE e f m j)) = 1 :=
          fun j ↦ constantCoeff_geomSeries _
        rw [Finset.prod_eq_one (fun t _ ↦ h1 t), Finset.prod_eq_one (fun j _ ↦ h2 j), mul_one]
      rw [eulerChar_congr k e0, hcoeff0, mul_one, evalPolyEuler_monomial, one_mul, ← hG,
        eulerCharClass_mk]
    | succ n =>
      have hEq1 := hker.2 n rfl
      rw [hKsucc, hS2] at hEq1
      let G' : InvertibleSheaf Y := InvertibleSheaf.tensorProduct G (T' jIdx)
      have hmkG' : LineBundleClass.mk G' =
          monomialClass val (d₀ + Finsupp.single (.tVar jIdx) 1) := by
        rw [LineBundleClass.mk_tensorProduct, hG, ← hvalT jIdx, monomialClass_add,
          monomialClass_single, pow_one]
      have hB1 := (ihi (Nat.le_of_succ_le hi) d₀ G hG (n + 1)).2
      have hB2 := (ihi (Nat.le_of_succ_le hi) (d₀ + Finsupp.single (.tVar jIdx) 1) G' hmkG' n).2
      have eG' : G.obj ⊗ ((T' jIdx).obj ⊗ (symPow Y n).obj (K jIdx.castSucc).obj) ≅
          G'.obj ⊗ (symPow Y n).obj (K ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩).obj :=
        (α_ G.obj (T' jIdx).obj _).symm ≪≫
          ((InvertibleSheaf.tensorProductObjIso G (T' jIdx)).symm ⊗ᵢ Iso.refl _)
      have hcoeff_succ : PowerSeries.coeff (n + 1)
          ((1 - PowerSeries.C (varT e f m jIdx) * PowerSeries.X) * Fprev) =
          PowerSeries.coeff (n + 1) Fprev - varT e f m jIdx * PowerSeries.coeff n Fprev := by
        rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul]
      have hmul_mon : MvPolynomial.monomial d₀ (1 : ℤ) *
          (varT e f m jIdx * PowerSeries.coeff n Fprev) =
          MvPolynomial.monomial (d₀ + Finsupp.single (.tVar jIdx) 1) (1 : ℤ) *
            PowerSeries.coeff n Fprev := by
        rw [← mul_assoc, varT_def, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      have hcast : jIdx.castSucc = ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩ := rfl
      rw [hEq1, eulerChar_congr k eG', hcast, hB1, hB2, hcoeff_succ, mul_sub, map_sub, hmul_mon]

end KernelChainEuler

section FlagTowerDefs

variable {X : Scheme.{u}}

/-- Data at stage `m` of the iterated projective flag bundle tower over `X`. -/
structure FlagStage (X : Scheme.{u}) (m : ℕ) where
  /-- The underlying flag-bundle scheme `Y_m` at stage `m`. -/
  scheme : Scheme.{u}
  /-- The structure projection `Y_m ⟶ X`. -/
  proj : scheme ⟶ X
  /-- The residual kernel vector bundle `E_m` on `Y_m`. -/
  kernel : FiniteLocallyFreeSheaf scheme
  /-- The `m` tautological line bundles `𝒪(1)` pulled back from stages `1, …, m`. -/
  tautLine : Fin m → InvertibleSheaf scheme

/-- Recursive construction of the `m`-step flag bundle `Y_m` over `X` starting from `E₀`:
`Y_0 = X`, `Y_{m+1} = ℙ(E_m)`, `E_{m+1} = ker(p_{m+1}^* E_m ↠ 𝒪_{Y_{m+1}}(1))`. -/
@[expose]
def flagStage (E₀ : FiniteLocallyFreeSheaf X) : ∀ m : ℕ, FlagStage X m
  | 0 =>
    { scheme := X
      proj := 𝟙 X
      kernel := E₀
      tautLine := Fin.elim0 }
  | m + 1 =>
    let S := flagStage E₀ m
    let p : projBundle S.kernel ⟶ S.scheme := projBundleToBase S.kernel
    { scheme := projBundle S.kernel
      proj := p ≫ S.proj
      kernel := projBundleKernel S.kernel
      tautLine := Fin.lastCases (projBundleO S.kernel 1)
        (fun i ↦ (InvertibleSheaf.pullback p).obj (S.tautLine i)) }

/-- The one-step projective bundle projection `Y_{m+1} = ℙ(E_m) ⟶ Y_m`. -/
@[expose]
def stepProj (E₀ : FiniteLocallyFreeSheaf X) (m : ℕ) :
    (flagStage E₀ (m + 1)).scheme ⟶ (flagStage E₀ m).scheme :=
  projBundleToBase (flagStage E₀ m).kernel

/-- The stage-`0` flag bundle scheme is `X`. -/
@[simp]
lemma flagStage_zero_scheme (E₀ : FiniteLocallyFreeSheaf X) :
    (flagStage E₀ 0).scheme = X := rfl

/-- The stage-`0` flag bundle projection is `𝟙 X`. -/
@[simp]
lemma flagStage_zero_proj (E₀ : FiniteLocallyFreeSheaf X) :
    (flagStage E₀ 0).proj = 𝟙 X := rfl

/-- The stage-`0` kernel bundle is `E₀`. -/
@[simp]
lemma flagStage_zero_kernel (E₀ : FiniteLocallyFreeSheaf X) :
    (flagStage E₀ 0).kernel = E₀ := rfl

/-- The stage-`(m + 1)` projection factors as `stepProj E₀ m ≫ (flagStage E₀ m).proj`. -/
@[simp]
lemma flagStage_succ_proj (E₀ : FiniteLocallyFreeSheaf X) (m : ℕ) :
    (flagStage E₀ (m + 1)).proj = stepProj E₀ m ≫ (flagStage E₀ m).proj := rfl

/-- The last tautological line bundle at stage `m + 1` is `𝒪(1)` of `ℙ(E_m)`. -/
@[simp]
lemma flagStage_succ_tautLine_last (E₀ : FiniteLocallyFreeSheaf X) (m : ℕ) :
    (flagStage E₀ (m + 1)).tautLine (Fin.last m) = projBundleO (flagStage E₀ m).kernel 1 := by
  dsimp [flagStage]
  exact Fin.lastCases_last

/-- Earlier tautological line bundles at stage `m + 1` are pulled back along `stepProj E₀ m`. -/
@[simp]
lemma flagStage_succ_tautLine_castSucc (E₀ : FiniteLocallyFreeSheaf X) (m : ℕ) (i : Fin m) :
    (flagStage E₀ (m + 1)).tautLine i.castSucc =
      (InvertibleSheaf.pullback (stepProj E₀ m)).obj ((flagStage E₀ m).tautLine i) := by
  dsimp [flagStage, stepProj]
  exact Fin.lastCases_castSucc i

/-- `S`-scheme structure on `(flagStage E₀ m).scheme`. -/
instance instOverFlagStage {S : Scheme.{u}} [X.Over S] (E₀ : FiniteLocallyFreeSheaf X) :
    ∀ m : ℕ, (flagStage E₀ m).scheme.Over S
  | 0 => inferInstanceAs (X.Over S)
  | m + 1 => @instOverProjBundle _ S (instOverFlagStage E₀ m) (flagStage E₀ m).kernel

/-- The one-step projection `stepProj E₀ m` is an `S`-scheme morphism. -/
instance instIsOverStepProj {S : Scheme.{u}} [X.Over S] (E₀ : FiniteLocallyFreeSheaf X)
    (m : ℕ) : (stepProj E₀ m).IsOver S :=
  @instIsOverProjBundleToBase _ S (instOverFlagStage E₀ m) (flagStage E₀ m).kernel

/-- The structure projection `(flagStage E₀ m).proj` is an `S`-scheme morphism. -/
instance instIsOverFlagStageProj {S : Scheme.{u}} [X.Over S] (E₀ : FiniteLocallyFreeSheaf X) :
    ∀ m : ℕ, (flagStage E₀ m).proj.IsOver S
  | 0 => ⟨Category.id_comp _⟩
  | m + 1 => by
    have : (flagStage E₀ m).proj.IsOver S := instIsOverFlagStageProj E₀ m
    exact ⟨by rw [flagStage_succ_proj, Category.assoc, HomIsOver.comp_over, HomIsOver.comp_over]⟩

/-- Each stage `(flagStage E₀ m).scheme` is quasi-compact whenever `X` is quasi-compact. -/
instance instCompactSpaceFlagStage [CompactSpace X] (E₀ : FiniteLocallyFreeSheaf X) :
    ∀ m : ℕ, CompactSpace (flagStage E₀ m).scheme
  | 0 => inferInstanceAs (CompactSpace X)
  | m + 1 => @instCompactSpaceProjBundle _ (instCompactSpaceFlagStage E₀ m) (flagStage E₀ m).kernel

/-- Each stage `(flagStage E₀ m).scheme` is separated whenever `X` is separated. -/
instance instIsSeparatedFlagStage [X.IsSeparated] (E₀ : FiniteLocallyFreeSheaf X) :
    ∀ m : ℕ, (flagStage E₀ m).scheme.IsSeparated
  | 0 => inferInstanceAs (X.IsSeparated)
  | m + 1 => @instIsSeparatedProjBundle _ (instIsSeparatedFlagStage E₀ m) (flagStage E₀ m).kernel

/-- Rank of the `m`-th kernel bundle on `Y_m`: `rank(E_m, y) = rank(E₀, π_m(y)) - m`. -/
theorem rank_flagStage_kernel (E₀ : FiniteLocallyFreeSheaf X) :
    ∀ (m : ℕ) (y : (flagStage E₀ m).scheme),
      (flagStage E₀ m).kernel.rank y = E₀.rank ((flagStage E₀ m).proj y) - m
  | 0, y => by
    simp [flagStage]
    rfl
  | m + 1, y => by
    let y' : projBundle (flagStage E₀ m).kernel := y
    change (projBundleKernel (flagStage E₀ m).kernel).rank y' = _
    rw [rank_projBundleKernel_apply]
    change (flagStage E₀ m).kernel.rank (stepProj E₀ m y) - 1 = _
    rw [rank_flagStage_kernel E₀ m (stepProj E₀ m y), Nat.sub_sub]
    rfl

/-- The pulled-back chain of kernel bundles `E_0^{(m)}, E_1^{(m)}, ..., E_m^{(m)}` on `Y_m`. -/
@[expose]
def flagKernelChain (E₀ : FiniteLocallyFreeSheaf X) :
    ∀ m : ℕ, Fin (m + 1) → FiniteLocallyFreeSheaf (flagStage E₀ m).scheme
  | 0 => fun _ ↦ E₀
  | m + 1 =>
    Fin.lastCases (projBundleKernel (flagStage E₀ m).kernel)
      (fun r ↦ (FiniteLocallyFreeSheaf.pullback (stepProj E₀ m)).obj (flagKernelChain E₀ m r))

/-- The last term of `flagKernelChain E₀ m` is the stage-`m` residual kernel bundle. -/
@[simp]
lemma flagKernelChain_last (E₀ : FiniteLocallyFreeSheaf X) :
    ∀ m : ℕ, flagKernelChain E₀ m (Fin.last m) = (flagStage E₀ m).kernel
  | 0 => rfl
  | m + 1 => by
    dsimp [flagKernelChain, flagStage]
    exact Fin.lastCases_last

/-- Earlier terms of `flagKernelChain E₀ (m + 1)` are pulled back along `stepProj E₀ m`. -/
lemma flagKernelChain_succ_castSucc (E₀ : FiniteLocallyFreeSheaf X) (m : ℕ) (r : Fin (m + 1)) :
    flagKernelChain E₀ (m + 1) r.castSucc =
      (FiniteLocallyFreeSheaf.pullback (stepProj E₀ m)).obj (flagKernelChain E₀ m r) := by
  dsimp [flagKernelChain, stepProj]
  exact Fin.lastCases_castSucc r

/-- Identification of the top bundle `E_0^{(m)}` of the kernel chain with `π_m^* E₀`. -/
def flagKernelChainZeroIso (E₀ : FiniteLocallyFreeSheaf X) :
    ∀ m : ℕ, (flagKernelChain E₀ m 0).obj ≅
      (Scheme.Modules.pullback (flagStage E₀ m).proj).obj E₀.obj
  | 0 => ((Scheme.Modules.pullbackId X).app E₀.obj).symm
  | m + 1 =>
    have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    eqToIso (by rw [h0, flagKernelChain_succ_castSucc, FiniteLocallyFreeSheaf.pullback_obj_obj]) ≪≫
      (Scheme.Modules.pullback (stepProj E₀ m)).mapIso (flagKernelChainZeroIso E₀ m) ≪≫
      (Scheme.Modules.pullbackComp (stepProj E₀ m) (flagStage E₀ m).proj).app E₀.obj

/-- Each adjacent pair in `flagKernelChain E₀ m` sits in a short exact sequence
`0 → E_{j+1}^{(m)} → E_j^{(m)} → T_j → 0` on `Y_m`. -/
theorem flagKernelChain_shortExact (E₀ : FiniteLocallyFreeSheaf X) :
    ∀ (m : ℕ) (j : Fin m),
      ∃ S : ShortComplex (flagStage E₀ m).scheme.Modules,
        S.ShortExact ∧
          S.X₁ = (flagKernelChain E₀ m j.succ).obj ∧
          S.X₂ = (flagKernelChain E₀ m j.castSucc).obj ∧
          S.X₃ = ((flagStage E₀ m).tautLine j).obj
  | 0, j => j.elim0
  | m + 1, j => by
    refine Fin.lastCases ?_ ?_ j
    · refine ⟨projBundleTautShortComplex (flagStage E₀ m).kernel,
        shortExact_projBundleTautShortComplex _, ?_, ?_, ?_⟩
      · change (projBundleKernel (flagStage E₀ m).kernel).obj =
          (flagKernelChain E₀ (m + 1) (Fin.last (m + 1))).obj
        rw [flagKernelChain_last]; rfl
      · change ((FiniteLocallyFreeSheaf.pullback (stepProj E₀ m)).obj
            (flagStage E₀ m).kernel).obj =
          (flagKernelChain E₀ (m + 1) (Fin.last m).castSucc).obj
        rw [flagKernelChain_succ_castSucc, flagKernelChain_last]
      · rw [flagStage_succ_tautLine_last]; rfl
    · intro j'
      obtain ⟨S, hS, hS1, hS2, hS3⟩ := flagKernelChain_shortExact E₀ m j'
      have hQ : S.X₂.IsQuasicoherent := by
        rw [hS2]
        let F : _root_.SheafOfModules (flagStage E₀ m).scheme.ringCatSheaf :=
          (flagKernelChain E₀ m j'.castSucc).obj
        have : F.IsLocallyFree := (flagKernelChain E₀ m j'.castSucc).property.1
        exact inferInstanceAs F.IsQuasicoherent
      let p := stepProj E₀ m
      refine ⟨ShortComplex.mk ((Scheme.Modules.pullback p).map S.f)
          ((Scheme.Modules.pullback p).map S.g)
          (by rw [← Functor.map_comp, S.zero, pullback_map_zero']),
        shortExact_pullback_of_invertible_right p hS ((flagStage E₀ m).tautLine j') hS3,
        ?_, ?_, ?_⟩
      · change (Scheme.Modules.pullback p).obj S.X₁ =
          (flagKernelChain E₀ (m + 1) j'.succ.castSucc).obj
        rw [hS1, flagKernelChain_succ_castSucc, FiniteLocallyFreeSheaf.pullback_obj_obj]
      · change (Scheme.Modules.pullback p).obj S.X₂ =
          (flagKernelChain E₀ (m + 1) j'.castSucc.castSucc).obj
        rw [hS2, flagKernelChain_succ_castSucc, FiniteLocallyFreeSheaf.pullback_obj_obj]
      · change (Scheme.Modules.pullback p).obj S.X₃ =
          ((flagStage E₀ (m + 1)).tautLine j'.castSucc).obj
        rw [hS3, flagStage_succ_tautLine_castSucc, InvertibleSheaf.pullback_obj_obj]

end FlagTowerDefs

section FlagPushforward

variable {X : Scheme.{u}}

/-- Base-level valuation `FlagVar e f 0 → LineBundleClass X` sending `eVar j ↦ [M j]` and
`fVar r ↦ [N r]`. -/
def baseFlagVal {e f : ℕ} (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X) :
    FlagVar e f 0 → LineBundleClass X
  | .eVar j => LineBundleClass.mk (M j)
  | .fVar r => LineBundleClass.mk (N r)
  | .tVar i => Fin.elim0 i

/-- Value of `baseFlagVal` on a base `E`-variable `eVar j`. -/
@[simp]
lemma baseFlagVal_eVar {e f : ℕ} (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X)
    (j : Fin e) :
    baseFlagVal M N (.eVar j) = LineBundleClass.mk (M j) := by
  rfl

/-- Value of `baseFlagVal` on a base `F`-variable `fVar r`. -/
@[simp]
lemma baseFlagVal_fVar {e f : ℕ} (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X)
    (r : Fin f) :
    baseFlagVal M N (.fVar r) = LineBundleClass.mk (N r) := by
  rfl

/-- Stage-`m` valuation `FlagVar e f m → LineBundleClass Y_m` sending `eVar j ↦ [π_m^* M j]`,
`fVar r ↦ [π_m^* N r]`, and `tVar i ↦ [T_i]`. -/
def flagStageVal {e f : ℕ} (E₀ : FiniteLocallyFreeSheaf X)
    (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X) (m : ℕ) :
    FlagVar e f m → LineBundleClass (flagStage E₀ m).scheme
  | .eVar j => LineBundleClass.mk ((InvertibleSheaf.pullback (flagStage E₀ m).proj).obj (M j))
  | .fVar r => LineBundleClass.mk ((InvertibleSheaf.pullback (flagStage E₀ m).proj).obj (N r))
  | .tVar i => LineBundleClass.mk ((flagStage E₀ m).tautLine i)

/-- Value of `flagStageVal` on a base `E`-variable `eVar j`. -/
@[simp]
lemma flagStageVal_eVar {e f : ℕ} (E₀ : FiniteLocallyFreeSheaf X)
    (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X) (m : ℕ) (j : Fin e) :
    flagStageVal E₀ M N m (.eVar j) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (flagStage E₀ m).proj).obj (M j)) := by
  rfl

/-- Value of `flagStageVal` on a base `F`-variable `fVar r`. -/
@[simp]
lemma flagStageVal_fVar {e f : ℕ} (E₀ : FiniteLocallyFreeSheaf X)
    (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X) (m : ℕ) (r : Fin f) :
    flagStageVal E₀ M N m (.fVar r) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (flagStage E₀ m).proj).obj (N r)) := by
  rfl

/-- Value of `flagStageVal` on a tautological variable `tVar i`. -/
@[simp]
lemma flagStageVal_tVar {e f : ℕ} (E₀ : FiniteLocallyFreeSheaf X)
    (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X) (m : ℕ) (i : Fin m) :
    flagStageVal E₀ M N m (.tVar i) =
      LineBundleClass.mk ((flagStage E₀ m).tautLine i) := by
  rfl

/-- At stage `0`, `flagStageVal` coincides with `baseFlagVal`. -/
lemma flagStageVal_zero {e f : ℕ} (E₀ : FiniteLocallyFreeSheaf X)
    (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X) :
    flagStageVal E₀ M N 0 = baseFlagVal M N := by
  funext v
  cases v with
  | eVar j =>
    change LineBundleClass.mk ((InvertibleSheaf.pullback (𝟙 X)).obj (M j)) = _
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_id]
    rfl
  | fVar r =>
    change LineBundleClass.mk ((InvertibleSheaf.pullback (𝟙 X)).obj (N r)) = _
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_id]
    rfl
  | tVar i => exact Fin.elim0 i

/-- `flagStageVal` at stage `m + 1` on `flagVarStepEmb` is the pullback from stage `m`. -/
lemma flagStageVal_stepEmb {e f : ℕ} (E₀ : FiniteLocallyFreeSheaf X)
    (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X) (m : ℕ)
    (v : FlagVar e f m) :
    flagStageVal E₀ M N (m + 1) (flagVarStepEmb e f m v) =
      LineBundleClass.pullbackHom (stepProj E₀ m) (flagStageVal E₀ M N m v) := by
  rw [LineBundleClass.pullbackHom_apply]
  cases v with
  | eVar j =>
    change LineBundleClass.mk
        ((InvertibleSheaf.pullback (stepProj E₀ m ≫ (flagStage E₀ m).proj)).obj (M j)) =
      LineBundleClass.pullback (stepProj E₀ m)
        (LineBundleClass.mk ((InvertibleSheaf.pullback (flagStage E₀ m).proj).obj (M j)))
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
  | fVar r =>
    change LineBundleClass.mk
        ((InvertibleSheaf.pullback (stepProj E₀ m ≫ (flagStage E₀ m).proj)).obj (N r)) =
      LineBundleClass.pullback (stepProj E₀ m)
        (LineBundleClass.mk ((InvertibleSheaf.pullback (flagStage E₀ m).proj).obj (N r)))
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
  | tVar i =>
    change LineBundleClass.mk ((flagStage E₀ (m + 1)).tautLine i.castSucc) =
      LineBundleClass.pullback (stepProj E₀ m)
        (LineBundleClass.mk ((flagStage E₀ m).tautLine i))
    rw [flagStage_succ_tautLine_castSucc, LineBundleClass.pullback_mk]

/-- Decomposition of a stage-`(m + 1)` monomial line bundle into a pullback from stage `m` and a
power of the last tautological line bundle. -/
lemma monomialClass_flagStageVal_succ {e f : ℕ} (E₀ : FiniteLocallyFreeSheaf X)
    (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X) (m : ℕ)
    (d : FlagVar e f (m + 1) →₀ ℕ) :
    monomialClass (flagStageVal E₀ M N (m + 1)) d =
      LineBundleClass.pullbackHom (stepProj E₀ m)
        (monomialClass (flagStageVal E₀ M N m)
          (d.mapDomain (flagVarSplitEquiv e f m)).some) *
      (LineBundleClass.mk ((flagStage E₀ (m + 1)).tautLine (Fin.last m))) ^
        (d (.tVar (Fin.last m))) := by
  let eqv := flagVarSplitEquiv e f m
  let d' : Option (FlagVar e f m) →₀ ℕ := d.mapDomain eqv
  have h1 : monomialClass (flagStageVal E₀ M N (m + 1)) d =
      d'.prod (fun o n ↦ flagStageVal E₀ M N (m + 1) (eqv.symm o) ^ n) := by
    dsimp only [monomialClass]
    rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    exact Finsupp.prod_congr fun v _ ↦ by rw [Equiv.symm_apply_apply]
  have h2 : d'.prod (fun o n ↦ flagStageVal E₀ M N (m + 1) (eqv.symm o) ^ n) =
      (flagStageVal E₀ M N (m + 1) (eqv.symm none) ^ d' none) *
        d'.some.prod (fun v n ↦ flagStageVal E₀ M N (m + 1) (eqv.symm (some v)) ^ n) :=
    d'.prod_option_index _ (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
  have hnone : d' none = d (.tVar (Fin.last m)) := by
    rw [Finsupp.mapDomain_equiv_apply]
    rfl
  have hsymm_none : eqv.symm none = .tVar (Fin.last m) := rfl
  have hsymm_some : ∀ v : FlagVar e f m, eqv.symm (some v) = flagVarStepEmb e f m v := by
    intro v; cases v <;> rfl
  rw [h1, h2, mul_comm, hnone, hsymm_none, pullbackHom_monomialClass]
  congr 1
  · dsimp only [monomialClass]
    refine Finsupp.prod_congr fun v _ ↦ ?_
    rw [hsymm_some v, flagStageVal_stepEmb]

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [CompactSpace X] [X.IsSeparated]

private theorem hasFiniteCohom_flagStage_and_step
    {e f : ℕ} (E₀ : FiniteLocallyFreeSheaf X)
    (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X)
    (hE₀ : HasLineBundleFiltration X e E₀.obj M)
    (hfin0 : ∀ d : FlagVar e f 0 →₀ ℕ,
      HasFiniteCohomClass k X (monomialClass (baseFlagVal M N) d)) :
    ∀ (m : ℕ), (∀ j < m, j + 2 ≤ e) →
      ∀ d : FlagVar e f m →₀ ℕ,
        HasFiniteCohomClass k (flagStage E₀ m).scheme
          (monomialClass (flagStageVal E₀ M N m) d) := by
  have hrankE₀ : ∀ x : X, E₀.rank x = e := by
    obtain ⟨hflf, hrank⟩ := hE₀.isFiniteLocallyFree_and_rank
    intro x
    exact (congrArg (fun fn ↦ fn x)
      (FiniteLocallyFreeSheaf.rank_eq_of_iso (Iso.refl E₀.obj : E₀.obj ≅
        (⟨E₀.obj, hflf⟩ : FiniteLocallyFreeSheaf X).obj))).trans (hrank x)
  intro m
  induction m with
  | zero =>
    intro _ d
    rw [flagStageVal_zero]
    exact hfin0 d
  | succ m ihm =>
    intro hm d
    have hmPrev : ∀ j < m, j + 2 ≤ e := fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)
    have hfinPrev := ihm hmPrev
    have hrankM : ∀ y : (flagStage E₀ m).scheme, 2 ≤ (flagStage E₀ m).kernel.rank y := by
      intro y
      rw [rank_flagStage_kernel, hrankE₀]
      have := hm m (Nat.lt_succ_self m)
      omega
    let dPrev : FlagVar e f m →₀ ℕ := (d.mapDomain (flagVarSplitEquiv e f m)).some
    let r : ℕ := d (.tVar (Fin.last m))
    obtain ⟨G, hG⟩ := LineBundleClass.mk_surjective (monomialClass (flagStageVal E₀ M N m) dPrev)
    let Gflf : FiniteLocallyFreeSheaf (flagStage E₀ m).scheme :=
      (InvertibleSheaf.toFiniteLocallyFree _).obj G
    have hK0 : HasLineBundleFiltration (flagStage E₀ m).scheme e (flagKernelChain E₀ m 0).obj
        (fun j ↦ (InvertibleSheaf.pullback (flagStage E₀ m).proj).obj (M j)) :=
      (hE₀.pullback (flagStage E₀ m).proj).of_iso (flagKernelChainZeroIso E₀ m).symm
    have hSym := (hasFiniteCohom_and_eulerChar_symPow_kernelChain k (flagStage E₀ m).scheme
      (fun j ↦ (InvertibleSheaf.pullback (flagStage E₀ m).proj).obj (M j))
      (flagStage E₀ m).tautLine
      (flagKernelChain E₀ m) hK0 (flagKernelChain_shortExact E₀ m)
      (flagStageVal E₀ M N m) (fun _ ↦ rfl) (fun _ ↦ rfl) hfinPrev
      m le_rfl dPrev G hG r).1
    have hlast : (⟨m, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hlast, flagKernelChain_last] at hSym
    have hPush : HasFiniteCohom k (flagStage E₀ (m + 1)).scheme
        (((FiniteLocallyFreeSheaf.pullback (stepProj E₀ m)).obj Gflf).obj ⊗
          tensorPow (projBundleO (flagStage E₀ m).kernel 1).obj r) :=
      (hasFiniteCohom_projBundle_tensorPow_iff k (flagStage E₀ m).kernel Gflf hrankM r).mpr hSym
    let Llast : InvertibleSheaf (flagStage E₀ (m + 1)).scheme :=
      (flagStage E₀ (m + 1)).tautLine (Fin.last m)
    have hmk : monomialClass (flagStageVal E₀ M N (m + 1)) d =
        LineBundleClass.mk ((InvertibleSheaf.pullback (stepProj E₀ m)).obj G) *
          LineBundleClass.mk ⟨tensorPow Llast.obj r, isInvertible_tensorPow Llast r⟩ := by
      rw [monomialClass_flagStageVal_succ, ← hG, mk_tensorPow, LineBundleClass.pullbackHom_apply,
        LineBundleClass.pullback_mk]
    rw [hmk, ← hasFiniteCohom_tensor_iff_class]
    let eObj : ((InvertibleSheaf.pullback (stepProj E₀ m)).obj G).obj ⊗
          tensorPow Llast.obj r ≅
        ((FiniteLocallyFreeSheaf.pullback (stepProj E₀ m)).obj Gflf).obj ⊗
          tensorPow (projBundleO (flagStage E₀ m).kernel 1).obj r :=
      (eqToIso (by
        rw [InvertibleSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]; rfl)) ⊗ᵢ
        eqToIso (by
          change tensorPow ((flagStage E₀ (m + 1)).tautLine (Fin.last m)).obj r = _
          rw [flagStage_succ_tautLine_last])
    exact (hasFiniteCohom_congr k eObj).mpr hPush

/-- **Finite cohomology on the `m`-step flag bundle**: if every base monomial has finite cohomology
and `∀ j < m, j + 2 ≤ e`, then every monomial line bundle on `Y_m` has finite cohomology. -/
theorem hasFiniteCohom_flagStage {e f : ℕ} (E₀ : FiniteLocallyFreeSheaf X)
    (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X)
    (hE₀ : HasLineBundleFiltration X e E₀.obj M)
    (hfin0 : ∀ d : FlagVar e f 0 →₀ ℕ, HasFiniteCohomClass k X (monomialClass (baseFlagVal M N) d))
    (m : ℕ) (hm : ∀ j < m, j + 2 ≤ e) (d : FlagVar e f m →₀ ℕ) :
    HasFiniteCohomClass k (flagStage E₀ m).scheme (monomialClass (flagStageVal E₀ M N m) d) :=
  hasFiniteCohom_flagStage_and_step k E₀ M N hE₀ hfin0 m hm d

/-- **One-step flag-bundle Euler-characteristic pushforward**: for `m + 2 ≤ e` and every
polynomial `P` on `Y_{m+1}`, `evalPolyEuler Y_{m+1} P = evalPolyEuler Y_m (flagPushStep m P)`. -/
theorem evalFlagEuler_step {e f : ℕ} (E₀ : FiniteLocallyFreeSheaf X)
    (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X)
    (hE₀ : HasLineBundleFiltration X e E₀.obj M)
    (hfin0 : ∀ d : FlagVar e f 0 →₀ ℕ, HasFiniteCohomClass k X (monomialClass (baseFlagVal M N) d))
    (m : ℕ) (hm : m + 2 ≤ e) (P : MvPolynomial (FlagVar e f (m + 1)) ℤ) :
    evalPolyEuler k (flagStage E₀ (m + 1)).scheme (flagStageVal E₀ M N (m + 1)) P =
      evalPolyEuler k (flagStage E₀ m).scheme (flagStageVal E₀ M N m) (flagPushStep e f m P) := by
  have hrankE₀ : ∀ x : X, E₀.rank x = e := by
    obtain ⟨hflf, hrank⟩ := hE₀.isFiniteLocallyFree_and_rank
    intro x
    exact (congrArg (fun fn ↦ fn x)
      (FiniteLocallyFreeSheaf.rank_eq_of_iso (Iso.refl E₀.obj : E₀.obj ≅
        (⟨E₀.obj, hflf⟩ : FiniteLocallyFreeSheaf X).obj))).trans (hrank x)
  have hrankM : ∀ y : (flagStage E₀ m).scheme, 2 ≤ (flagStage E₀ m).kernel.rank y := by
    intro y
    rw [rank_flagStage_kernel, hrankE₀]
    omega
  have hfinPrev : ∀ d : FlagVar e f m →₀ ℕ,
      HasFiniteCohomClass k (flagStage E₀ m).scheme (monomialClass (flagStageVal E₀ M N m) d) :=
    hasFiniteCohom_flagStage k E₀ M N hE₀ hfin0 m (fun j hj ↦ by omega)
  have hK0 : HasLineBundleFiltration (flagStage E₀ m).scheme e (flagKernelChain E₀ m 0).obj
      (fun j ↦ (InvertibleSheaf.pullback (flagStage E₀ m).proj).obj (M j)) :=
    (hE₀.pullback (flagStage E₀ m).proj).of_iso (flagKernelChainZeroIso E₀ m).symm
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, map_add, map_add, hP, hQ]
  | monomial d c =>
    let dPrev : FlagVar e f m →₀ ℕ := (d.mapDomain (flagVarSplitEquiv e f m)).some
    let r : ℕ := d (.tVar (Fin.last m))
    obtain ⟨G, hG⟩ := LineBundleClass.mk_surjective (monomialClass (flagStageVal E₀ M N m) dPrev)
    let Gflf : FiniteLocallyFreeSheaf (flagStage E₀ m).scheme :=
      (InvertibleSheaf.toFiniteLocallyFree _).obj G
    have hSym := (hasFiniteCohom_and_eulerChar_symPow_kernelChain k (flagStage E₀ m).scheme
      (fun j ↦ (InvertibleSheaf.pullback (flagStage E₀ m).proj).obj (M j))
      (flagStage E₀ m).tautLine
      (flagKernelChain E₀ m) hK0 (flagKernelChain_shortExact E₀ m)
      (flagStageVal E₀ M N m) (fun _ ↦ rfl) (fun _ ↦ rfl) hfinPrev
      m le_rfl dPrev G hG r).2
    have hlast : (⟨m, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hlast, flagKernelChain_last] at hSym
    let Llast : InvertibleSheaf (flagStage E₀ (m + 1)).scheme :=
      (flagStage E₀ (m + 1)).tautLine (Fin.last m)
    have hmk : monomialClass (flagStageVal E₀ M N (m + 1)) d =
        LineBundleClass.mk ((InvertibleSheaf.pullback (stepProj E₀ m)).obj G) *
          LineBundleClass.mk ⟨tensorPow Llast.obj r, isInvertible_tensorPow Llast r⟩ := by
      rw [monomialClass_flagStageVal_succ, ← hG, mk_tensorPow, LineBundleClass.pullbackHom_apply,
        LineBundleClass.pullback_mk]
    let eObj : ((InvertibleSheaf.pullback (stepProj E₀ m)).obj G).obj ⊗
          tensorPow Llast.obj r ≅
        ((FiniteLocallyFreeSheaf.pullback (stepProj E₀ m)).obj Gflf).obj ⊗
          tensorPow (projBundleO (flagStage E₀ m).kernel 1).obj r :=
      (eqToIso (by
        rw [InvertibleSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]; rfl)) ⊗ᵢ
        eqToIso (by
          change tensorPow ((flagStage E₀ (m + 1)).tautLine (Fin.last m)).obj r = _
          rw [flagStage_succ_tautLine_last])
    have hEulerPush : eulerChar k (flagStage E₀ (m + 1)).scheme
          (((FiniteLocallyFreeSheaf.pullback (stepProj E₀ m)).obj Gflf).obj ⊗
            tensorPow (projBundleO (flagStage E₀ m).kernel 1).obj r) =
        eulerChar k (flagStage E₀ m).scheme
          (Gflf.obj ⊗ (symPow (flagStage E₀ m).scheme r).obj (flagStage E₀ m).kernel.obj) :=
      eulerChar_projBundle_tensorPow_eq k (flagStage E₀ m).kernel Gflf hrankM r
    have hPush : eulerCharClass k (flagStage E₀ (m + 1)).scheme
          (monomialClass (flagStageVal E₀ M N (m + 1)) d) =
        evalPolyEuler k (flagStage E₀ m).scheme (flagStageVal E₀ M N m)
          (MvPolynomial.monomial dPrev 1 * symKernPoly e f m r) := by
      rw [hmk, ← eulerChar_tensor_eq_class, eulerChar_congr k eObj, hEulerPush]
      change eulerChar k (flagStage E₀ m).scheme
          (G.obj ⊗ (symPow (flagStage E₀ m).scheme r).obj (flagStage E₀ m).kernel.obj) = _
      rw [hSym, symKernPoly_def, symKernSeries_def]
    have hRhs : flagPushStep e f m (MvPolynomial.monomial d c) =
        c • (MvPolynomial.monomial dPrev 1 * symKernPoly e f m r) := by
      rw [flagPushStep_def, flagSplitEquiv_monomial, polyEvalSeq_monomial,
        ← _root_.smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [evalPolyEuler_monomial, hPush, hRhs, _root_.map_smul, smul_eq_mul]

/-- **Iterated flag-bundle Euler-characteristic pushforward**: for `∀ j < p, j + 2 ≤ e`
(in particular whenever `p + 1 ≤ e`), evaluating any polynomial `P` on `Y_p` equals evaluating
`flagPushIter e f p P` on the base scheme `X`. -/
theorem evalFlagEuler_iter {e f : ℕ} (E₀ : FiniteLocallyFreeSheaf X)
    (M : Fin e → InvertibleSheaf X) (N : Fin f → InvertibleSheaf X)
    (hE₀ : HasLineBundleFiltration X e E₀.obj M)
    (hfin0 : ∀ d : FlagVar e f 0 →₀ ℕ,
      HasFiniteCohomClass k X (monomialClass (baseFlagVal M N) d)) :
    ∀ (p : ℕ), (∀ j < p, j + 2 ≤ e) → ∀ P : MvPolynomial (FlagVar e f p) ℤ,
      evalPolyEuler k (flagStage E₀ p).scheme (flagStageVal E₀ M N p) P =
        evalPolyEuler k X (baseFlagVal M N) (flagPushIter e f p P)
  | 0, _, P => by
    rw [flagPushIter_zero, flagStageVal_zero]
    rfl
  | p + 1, hp, P => by
    rw [flagPushIter_succ,
      evalFlagEuler_step k E₀ M N hE₀ hfin0 p (hp p (Nat.lt_succ_self p)) P,
      evalFlagEuler_iter E₀ M N hE₀ hfin0 p (fun j hj ↦ hp j (Nat.lt_succ_of_lt hj))]

end FlagPushforward

end AlgebraicGeometry.BrillNoetherModuli.FlagBundleTower
