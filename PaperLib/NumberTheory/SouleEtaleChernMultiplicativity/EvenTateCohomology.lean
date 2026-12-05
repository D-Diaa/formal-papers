module

public import PaperLib.NumberTheory.SouleEtaleChernMultiplicativity.PadicTateCohomology
public import PaperLib.NumberTheory.SouleEtaleChernMultiplicativity.TateTwistCohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeCast

import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Assoc
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded.Comm
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Unit

/-!
# Even-Degree Graded Commutative Tate Cohomology Rings and Splitting Chern Classes

This module constructs the even-degree graded commutative cup-product rings on mod-$m$ Galois
cohomology and $p$-adic inverse-limit Tate cohomology together with graded splitting-principle
Chern classes and Whitney sum multiplicativity under standard Lean axioms, building on
`PadicTateCohomology`:

1. **Even-degree graded commutativity via cyclic roots of unity**:
   `modMTateTwistMulPairing_swap` and `modMTateTwistMulPairing_cup_even_comm`, showing that
   because $\mu_m(F^{\mathrm{s}})$ is cyclic for $m \ne 0$, cup products in even degrees $2i$
   with twist $i$ are strictly graded-commutative, endowing `EvenModMGaloisCohomologyRing F m`
   and `EvenPadicTateCohomologyRing F p` with `DirectSum.GCommRing` structures and level-$r$
   graded ring projections `evenPadicTateProjRingHom`.
2. **Graded and $p$-adic splitting-principle Chern classes**:
   `gradedSplittingChernClass`, `modMGaloisSplittingChernClass`, `padicTateSplittingChernClass`,
   `padicTateSplittingChernClass_proj`, `modMGaloisSplittingChernClass_whitneySum`, and
   `padicTateSplittingChernClass_whitneySum`.
3. **Non-vacuity witness** over $\mathbb{Q}$.
-/

public section

open CategoryTheory AlgebraicTopology
open TauCeti (AbsoluteGaloisGroup)
open scoped DirectSum TensorProduct Polynomial

universe u

namespace NumberTheory.SouleEtaleChernMultiplicativity

/-! ### 1. Even-Degree Graded Commutativity on Mod-$m$ and $p$-Adic Tate Cohomology -/

section EvenTateCohomologyRing

private theorem topModuleCat_one_smul {R : Type*} [Ring R] [TopologicalSpace R]
    (M : TopModuleCat R) (x : M) : (1 : R) • x = x :=
  one_smul R x

variable (F : Type u) [Field F]

private theorem eqToHom_modMTateTwistRep_toTensor (m : ℕ) {i j : ℕ} (h : i = j)
    (x : ModMTateTwist F m i) :
    ((eqToHom (congrArg (modMTateTwistRep F m) h)).hom x).toTensor =
      TensorPower.cast (ZMod m) (TauCeti.KummerCoeff F m) h x.toTensor := by
  subst h; simp; rfl

private theorem coeffMap_eqToHom_heq (m : ℕ) {i j k : ℕ} (h : i = j)
    (x : continuousCohomology k (modMTateTwistRep F m i)) :
    TauCeti.ContinuousCohomology.coeffMap
        (eqToHom (congrArg (modMTateTwistRep F m) h)) k x ≍ x := by
  subst h; simp

private noncomputable def evenPostcompPairing {R : Type*} [CommRing R] [TopologicalSpace R]
    {G : Type u} [Group G] {X Y Z Z' : TopRep.{u} R G}
    (P : TauCeti.TopPairing X Y Z) (e : Z ⟶ Z') : TauCeti.TopPairing X Y Z' where
  bil := P.bil.compr₂ e.hom.toContinuousLinearMap.toLinearMap
  cont := e.hom.continuous.comp P.cont
  equivariant g x y := by
    simp only [LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe, P.equivariant]
    exact e.hom.isIntertwining g (P.bil x y)

private theorem coeffMap_cup_eq_evenPostcomp {R : Type*} [CommRing R] [TopologicalSpace R]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z Z' : TopRep.{u} R G} (P : TauCeti.TopPairing X Y Z) (e : Z ⟶ Z')
    (a b : ℕ) (x : continuousCohomology a X) (y : continuousCohomology b Y) :
    TauCeti.ContinuousCohomology.coeffMap e (a + b) (P.cup a b x y) =
      (evenPostcompPairing P e).cup a b x y := by
  have h := P.cup_coeffMap (evenPostcompPairing P e) (𝟙 X) (𝟙 Y) e
    (fun x y ↦ by simp [evenPostcompPairing, ContIntertwiningMap.id_apply]; rfl) a b x y
  simpa using h

private theorem modMTateTwist_tprod_append_swap (m a b : ℕ) [NeZero m]
    (p : Fin a → TauCeti.KummerCoeff F m) (q : Fin b → TauCeti.KummerCoeff F m) :
    TensorPower.cast (ZMod m) (TauCeti.KummerCoeff F m) (Nat.add_comm b a)
        (ModMTateTwist.tprod F (Fin.append q p)).toTensor =
      (ModMTateTwist.tprod F (Fin.append p q)).toTensor := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity m (SeparableClosure F))
  let ζ : TauCeti.KummerCoeff F m := Additive.ofMul g
  have hgen : ∀ x : TauCeti.KummerCoeff F m, ∃ c : ZMod m, c • ζ = x := fun x ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg x.toMul)
    refine ⟨(k : ZMod m), Additive.toMul.injective ?_⟩
    rw [Int.cast_smul_eq_zsmul]
    simpa [ζ] using hk
  choose rp hrp using fun i ↦ hgen (p i)
  choose rq hrq using fun j ↦ hgen (q j)
  rw [ModMTateTwist.toTensor_tprod, ModMTateTwist.toTensor_tprod, TensorPower.cast_tprod]
  have hl : (Fin.append q p ∘ Fin.cast (Nat.add_comm b a).symm) =
      fun k ↦ (Fin.append rq rp (Fin.cast (Nat.add_comm a b) k)) • ζ := by
    funext k
    change Fin.append q p (Fin.cast (Nat.add_comm b a).symm k) =
      Fin.append rq rp (Fin.cast (Nat.add_comm b a).symm k) • ζ
    refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) (Fin.cast (Nat.add_comm b a).symm k)
    · simp [hrq j]
    · simp [hrp i]
  have hr : Fin.append p q = fun k ↦ Fin.append rp rq k • ζ := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [hrp i]
    · simp [hrq j]
  rw [hl, hr, (PiTensorProduct.tprod (ZMod m)).map_smul_univ,
    (PiTensorProduct.tprod (ZMod m)).map_smul_univ]
  congr 1
  simp only [RingHom.id_apply]
  have hperm : ∏ k : Fin (a + b), Fin.append rq rp (Fin.cast (Nat.add_comm a b) k) =
      ∏ k : Fin (b + a), Fin.append rq rp k :=
    Fintype.prod_equiv (Fin.castOrderIso (Nat.add_comm a b)).toEquiv _ _ fun _ ↦ rfl
  rw [hperm, Fin.prod_univ_add, Fin.prod_univ_add, mul_comm]
  simp only [Fin.append_left, Fin.append_right]

/-- Because $\mu_m(F^{\mathrm{s}})$ is cyclic for $m \ne 0$, the tensor-power multiplication
pairing `modMTateTwistMulPairing` is symmetric up to the canonical degree transport $b + a = a + b$.
-/
theorem modMTateTwistMulPairing_swap (m a b : ℕ) [NeZero m]
    (x : ModMTateTwist F m a) (y : ModMTateTwist F m b) :
    (eqToHom (congrArg (modMTateTwistRep F m) (Nat.add_comm b a))).hom
        ((modMTateTwistMulPairing F m b a).bil y x) =
      (modMTateTwistMulPairing F m a b).bil x y := by
  induction x using ModMTateTwist.induction_on with
  | smul_tprod r p =>
    induction y using ModMTateTwist.induction_on with
    | smul_tprod s q =>
      rw [modMTateTwistMulPairing_bil_smul_tprod, modMTateTwistMulPairing_bil_smul_tprod,
        mul_comm s r]
      apply ModMTateTwist.ext
      have h1 :
          ((eqToHom (congrArg (modMTateTwistRep F m) (Nat.add_comm b a))).hom
            ((r * s) • ModMTateTwist.tprod F (Fin.append q p))).toTensor =
            (r * s) • TensorPower.cast (ZMod m) (TauCeti.KummerCoeff F m) (Nat.add_comm b a)
              (ModMTateTwist.tprod F (Fin.append q p)).toTensor :=
        (eqToHom_modMTateTwistRep_toTensor F m (Nat.add_comm b a) _).trans
          (by
            rw [ModMTateTwist.toTensor_smul]
            exact (TensorPower.cast (ZMod m) (TauCeti.KummerCoeff F m)
              (Nat.add_comm b a)).map_smul (r * s) _)
      have h2 :
          ((r * s) • ModMTateTwist.tprod F (Fin.append p q)).toTensor =
            (r * s) • (ModMTateTwist.tprod F (Fin.append p q)).toTensor :=
        ModMTateTwist.toTensor_smul (r * s) _
      exact h1.trans ((congrArg ((r * s) • ·)
        (modMTateTwist_tprod_append_swap F m a b p q)).trans h2.symm)
    | add y₁ y₂ hy₁ hy₂ =>
      have hl : (modMTateTwistMulPairing F m b a).bil (y₁ + y₂) (r • ModMTateTwist.tprod F p) =
          (modMTateTwistMulPairing F m b a).bil y₁ (r • ModMTateTwist.tprod F p) +
            (modMTateTwistMulPairing F m b a).bil y₂ (r • ModMTateTwist.tprod F p) := by
        simp only [← modMTateTwistMulBiadd_apply]
        rw [map_add, AddMonoidHom.add_apply]
        simp only [modMTateTwistMulBiadd_apply]
        rfl
      have hr : (modMTateTwistMulPairing F m a b).bil (r • ModMTateTwist.tprod F p) (y₁ + y₂) =
          (modMTateTwistMulPairing F m a b).bil (r • ModMTateTwist.tprod F p) y₁ +
            (modMTateTwistMulPairing F m a b).bil (r • ModMTateTwist.tprod F p) y₂ := by
        simp only [← modMTateTwistMulBiadd_apply]
        rw [map_add]
        simp only [modMTateTwistMulBiadd_apply]
        rfl
      exact (congrArg _ hl).trans
        ((map_add _ _ _).trans ((congrArg₂ (· + ·) hy₁ hy₂).trans hr.symm))
  | add x₁ x₂ hx₁ hx₂ =>
    have hl : (modMTateTwistMulPairing F m b a).bil y (x₁ + x₂) =
        (modMTateTwistMulPairing F m b a).bil y x₁ +
          (modMTateTwistMulPairing F m b a).bil y x₂ := by
      simp only [← modMTateTwistMulBiadd_apply]
      rw [map_add]
      simp only [modMTateTwistMulBiadd_apply]
      rfl
    have hr : (modMTateTwistMulPairing F m a b).bil (x₁ + x₂) y =
        (modMTateTwistMulPairing F m a b).bil x₁ y +
          (modMTateTwistMulPairing F m a b).bil x₂ y := by
      simp only [← modMTateTwistMulBiadd_apply]
      rw [map_add, AddMonoidHom.add_apply]
      simp only [modMTateTwistMulBiadd_apply]
      rfl
    exact (congrArg _ hl).trans ((map_add _ _ _).trans ((congrArg₂ (· + ·) hx₁ hx₂).trans hr.symm))

/-- **Even-degree cup-product commutativity**: for $m \ne 0$, $x \in H_{\mathrm{cont}}^{2i}(G_F,
\mu_m^{\otimes i})$, and $y \in H_{\mathrm{cont}}^{2j}(G_F, \mu_m^{\otimes j})$, the cup product
$x \smile y$ equals the degree- and twist-transported cup product $y \smile x$. -/
theorem modMTateTwistMulPairing_cup_even_comm (m i j : ℕ) [NeZero m]
    (x : continuousCohomology (2 * i) (modMTateTwistRep F m i))
    (y : continuousCohomology (2 * j) (modMTateTwistRep F m j)) :
    (modMTateTwistMulPairing F m i j).cup (2 * i) (2 * j) x y =
      (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m (i + j))
          (Nat.add_comm (2 * j) (2 * i))).hom
        (TauCeti.ContinuousCohomology.coeffMap
          (eqToHom (congrArg (modMTateTwistRep F m) (Nat.add_comm j i))) (2 * j + 2 * i)
          ((modMTateTwistMulPairing F m j i).cup (2 * j) (2 * i) y x)) := by
  have hgc :
      (modMTateTwistMulPairing F m i j).cup (2 * i) (2 * j) x y =
        (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m (i + j))
          (Nat.add_comm (2 * j) (2 * i))).hom
          ((modMTateTwistMulPairing F m i j).flip.cup (2 * j) (2 * i) y x) := by
    refine ((modMTateTwistMulPairing F m i j).cup_gradedComm (2 * i) (2 * j) x y).trans
      (congrArg _ ?_)
    have hsign : (-1 : ℤ) ^ ((2 * i) * (2 * j)) = 1 := by
      have heven : Even ((2 * i) * (2 * j)) := ⟨2 * i * j, by ring⟩
      exact heven.neg_one_pow
    rw [hsign]
    exact topModuleCat_one_smul _ _
  have hbil :
      (modMTateTwistMulPairing F m i j).flip =
        evenPostcompPairing (modMTateTwistMulPairing F m j i)
          (eqToHom (congrArg (modMTateTwistRep F m) (Nat.add_comm j i))) := by
    ext p q
    rw [TauCeti.TopPairing.flip_bil]
    change (modMTateTwistMulPairing F m i j).bil q p =
      (eqToHom (congrArg (modMTateTwistRep F m) (Nat.add_comm j i))).hom
        ((modMTateTwistMulPairing F m j i).bil p q)
    exact (modMTateTwistMulPairing_swap F m i j q p).symm
  rw [hgc, hbil, ← coeffMap_cup_eq_evenPostcomp]

/-- Nominal wrapper for degree-$2i$, twist-$i$ mod-$m$ continuous Galois cohomology, isolating
`DirectSum.GCommRing` instances on degree $0$ from `ModMGaloisCohomologyRing`. -/
@[ext] structure EvenModMTateGrade (m i : ℕ) : Type u where
  /-- Underlying class in $H_{\mathrm{cont}}^{2i}(G_F, \mu_m^{\otimes i})$. -/
  val : continuousCohomology (2 * i) (modMTateTwistRep F m i)

namespace EvenModMTateGrade

variable {F}

noncomputable instance instZero (m i : ℕ) : Zero (EvenModMTateGrade F m i) := ⟨⟨0⟩⟩

noncomputable instance instAdd (m i : ℕ) : Add (EvenModMTateGrade F m i) :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

noncomputable instance instNeg (m i : ℕ) : Neg (EvenModMTateGrade F m i) := ⟨fun x ↦ ⟨-x.val⟩⟩

noncomputable instance instSub (m i : ℕ) : Sub (EvenModMTateGrade F m i) :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

noncomputable instance instSMulNat (m i : ℕ) : SMul ℕ (EvenModMTateGrade F m i) :=
  ⟨fun k x ↦ ⟨k • x.val⟩⟩

noncomputable instance instSMulInt (m i : ℕ) : SMul ℤ (EvenModMTateGrade F m i) :=
  ⟨fun k x ↦ ⟨k • x.val⟩⟩

@[simp, grind =] theorem val_zero (m i : ℕ) : (0 : EvenModMTateGrade F m i).val = 0 := rfl

@[simp, grind =] theorem val_add {m i : ℕ} (x y : EvenModMTateGrade F m i) :
    (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem val_neg {m i : ℕ} (x : EvenModMTateGrade F m i) : (-x).val = -x.val := rfl

@[simp, grind =] theorem val_sub {m i : ℕ} (x y : EvenModMTateGrade F m i) :
    (x - y).val = x.val - y.val := rfl

@[simp, grind =] theorem val_nsmul {m i : ℕ} (k : ℕ) (x : EvenModMTateGrade F m i) :
    (k • x).val = k • x.val := rfl

@[simp, grind =] theorem val_zsmul {m i : ℕ} (k : ℤ) (x : EvenModMTateGrade F m i) :
    (k • x).val = k • x.val := rfl

noncomputable instance instAddCommGroup (m i : ℕ) : AddCommGroup (EvenModMTateGrade F m i) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ c x := by ext; exact succ_nsmul x.val c
  zsmul := (· • ·)
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' c x := by ext; exact SubNegMonoid.zsmul_succ' c x.val
  zsmul_neg' c x := by
    ext; change (Int.negSucc c) • x.val = -(((c + 1 : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one]
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

end EvenModMTateGrade

/-- The **even-degree mod-$m$ Galois cohomology ring**
$\bigoplus_{i \in \mathbb{N}} H_{\mathrm{cont}}^{2i}(G_F, \mu_m^{\otimes i})$. -/
abbrev EvenModMGaloisCohomologyRing (m : ℕ) : Type u :=
  ⨁ i : ℕ, EvenModMTateGrade F m i

private theorem two_mul_add_eq (i j : ℕ) : 2 * i + 2 * j = 2 * (i + j) := (Nat.mul_add 2 i j).symm

/-- Canonical degree-$0$ multiplicative unit class $1 \in H_{\mathrm{cont}}^0(G_F,
\mu_m^{\otimes 0})$. -/
noncomputable def evenOneVal (m : ℕ) :
    continuousCohomology 0 (modMTateTwistRep F m 0) :=
  let u₀ : ModMTateTwist F m 0 := ModMTateTwist.tprod F Fin.elim0
  TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0) u₀
    (fun g ↦ modMTateTwist_zero_smul F m g u₀)

/-- Even-degree graded cup product pairing $H_{\mathrm{cont}}^{2i}(G_F, \mu_m^{\otimes i})
\times H_{\mathrm{cont}}^{2j}(G_F, \mu_m^{\otimes j}) \to
H_{\mathrm{cont}}^{2(i+j)}(G_F, \mu_m^{\otimes (i+j)})$. -/
noncomputable def evenMulVal (m : ℕ) {i j : ℕ}
    (x : continuousCohomology (2 * i) (modMTateTwistRep F m i))
    (y : continuousCohomology (2 * j) (modMTateTwistRep F m j)) :
    continuousCohomology (2 * (i + j)) (modMTateTwistRep F m (i + j)) :=
  (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m (i + j))
    (two_mul_add_eq i j)).hom ((modMTateTwistMulPairing F m i j).cup (2 * i) (2 * j) x y)

private theorem evenOneVal_mul_heq (m i : ℕ)
    (x : continuousCohomology (2 * i) (modMTateTwistRep F m i)) :
    evenMulVal F m (evenOneVal F m) x ≍ x := by
  let u₀ : ModMTateTwist F m 0 := ModMTateTwist.tprod F Fin.elim0
  let hu₀ : ∀ g : AbsoluteGaloisGroup F, (modMTateTwistRep F m 0).ρ g u₀ = u₀ :=
    fun g ↦ modMTateTwist_zero_smul F m g u₀
  let e : modMTateTwistRep F m (0 + i) ⟶ modMTateTwistRep F m i :=
    eqToHom (congrArg (modMTateTwistRep F m) (Nat.zero_add i))
  have hleft : ∀ v : ModMTateTwist F m i,
      (evenPostcompPairing (modMTateTwistMulPairing F m 0 i) e).bil u₀ v = v := fun v ↦ by
    apply ModMTateTwist.ext
    exact (eqToHom_modMTateTwistRep_toTensor F m (Nat.zero_add i) _).trans
      ((congrArg (TensorPower.cast (ZMod m) (TauCeti.KummerCoeff F m) (Nat.zero_add i))
        (modMTateTwistMulPairing_bil_toTensor F m 0 i u₀ v)).trans
        (TensorPower.one_mul v.toTensor))
  have h2 : TauCeti.ContinuousCohomology.coeffMap e (2 * 0 + 2 * i)
      ((modMTateTwistMulPairing F m 0 i).cup (2 * 0) (2 * i) (evenOneVal F m) x) =
      (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m i)
        (Nat.zero_add (2 * i)).symm).hom x := by
    rw [coeffMap_cup_eq_evenPostcomp]
    exact (evenPostcompPairing (modMTateTwistMulPairing F m 0 i) e).cup_one_left
      u₀ hleft hu₀ (2 * i) x
  refine (TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq
    (two_mul_add_eq 0 i) _).trans ?_
  exact (coeffMap_eqToHom_heq F m (Nat.zero_add i) _).symm.trans ((heq_of_eq h2).trans
    (TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq (Nat.zero_add (2 * i)).symm x))

private theorem evenMul_oneVal_heq (m i : ℕ)
    (x : continuousCohomology (2 * i) (modMTateTwistRep F m i)) :
    evenMulVal F m x (evenOneVal F m) ≍ x := by
  let u₀ : ModMTateTwist F m 0 := ModMTateTwist.tprod F Fin.elim0
  let hu₀ : ∀ g : AbsoluteGaloisGroup F, (modMTateTwistRep F m 0).ρ g u₀ = u₀ :=
    fun g ↦ modMTateTwist_zero_smul F m g u₀
  have hright : ∀ v : ModMTateTwist F m i,
      (modMTateTwistMulPairing F m i 0).bil v u₀ = v := fun v ↦ by
    apply ModMTateTwist.ext; rw [modMTateTwistMulPairing_bil_toTensor]
    have hm1 := TensorPower.mul_one v.toTensor
    rw [TensorPower.cast_refl, LinearEquiv.refl_apply] at hm1; exact hm1
  refine (TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq
    (two_mul_add_eq i 0) _).trans ?_
  exact heq_of_eq ((modMTateTwistMulPairing F m i 0).cup_one_right u₀ hright hu₀ (2 * i) x)

private theorem cup_degreeCast_left {R : Type*} [CommRing R] [TopologicalSpace R]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z : TopRep.{u} R G} (P : TauCeti.TopPairing X Y Z) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (n : ℕ) (x : continuousCohomology m₁ X) (y : continuousCohomology n Y) :
    P.cup m₂ n ((TauCeti.ContinuousCohomology.degreeCast X hm).hom x) y =
      (TauCeti.ContinuousCohomology.degreeCast Z (congrArg (· + n) hm)).hom (P.cup m₁ n x y) := by
  subst hm; simp

private theorem cup_degreeCast_right {R : Type*} [CommRing R] [TopologicalSpace R]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z : TopRep.{u} R G} (P : TauCeti.TopPairing X Y Z) (m : ℕ) {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (x : continuousCohomology m X) (y : continuousCohomology n₁ Y) :
    P.cup m n₂ x ((TauCeti.ContinuousCohomology.degreeCast Y hn).hom y) =
      (TauCeti.ContinuousCohomology.degreeCast Z (congrArg (m + ·) hn)).hom (P.cup m n₁ x y) := by
  subst hn; simp

private theorem evenMul_assoc_heq (m a b c : ℕ)
    (x : continuousCohomology (2 * a) (modMTateTwistRep F m a))
    (y : continuousCohomology (2 * b) (modMTateTwistRep F m b))
    (z : continuousCohomology (2 * c) (modMTateTwistRep F m c)) :
    evenMulVal F m (evenMulVal F m x y) z ≍ evenMulVal F m x (evenMulVal F m y z) := by
  let h : a + b + c = a + (b + c) := Nat.add_assoc a b c
  let e : modMTateTwistRep F m (a + b + c) ⟶ modMTateTwistRep F m (a + (b + c)) :=
    eqToHom (congrArg (modMTateTwistRep F m) h)
  have hcoeff : ∀ (u : ModMTateTwist F m a) (v : ModMTateTwist F m b)
      (w : ModMTateTwist F m c),
      (evenPostcompPairing (modMTateTwistMulPairing F m (a + b) c) e).bil
          ((modMTateTwistMulPairing F m a b).bil u v) w =
        (modMTateTwistMulPairing F m a (b + c)).bil u
          ((modMTateTwistMulPairing F m b c).bil v w) := fun u v w ↦ by
    apply ModMTateTwist.ext
    have he1 := eqToHom_modMTateTwistRep_toTensor F m h
      ((modMTateTwistMulPairing F m (a + b) c).bil
        ((modMTateTwistMulPairing F m a b).bil u v) w)
    have he2 : (((modMTateTwistMulPairing F m (a + b) c).bil
        ((modMTateTwistMulPairing F m a b).bil u v) w)).toTensor =
        GradedMonoid.GMul.mul
          (A := fun n ↦ TensorPower (ZMod m) n (TauCeti.KummerCoeff F m))
          (GradedMonoid.GMul.mul
            (A := fun n ↦ TensorPower (ZMod m) n (TauCeti.KummerCoeff F m))
            u.toTensor v.toTensor) w.toTensor :=
      (modMTateTwistMulPairing_bil_toTensor F m (a + b) c _ w).trans
        (congrArg (fun t ↦ GradedMonoid.GMul.mul
            (A := fun n ↦ TensorPower (ZMod m) n (TauCeti.KummerCoeff F m)) t w.toTensor)
          (modMTateTwistMulPairing_bil_toTensor F m a b u v))
    have he3 : (((modMTateTwistMulPairing F m a (b + c)).bil u
        ((modMTateTwistMulPairing F m b c).bil v w))).toTensor =
        GradedMonoid.GMul.mul
          (A := fun n ↦ TensorPower (ZMod m) n (TauCeti.KummerCoeff F m))
          u.toTensor
          (GradedMonoid.GMul.mul
            (A := fun n ↦ TensorPower (ZMod m) n (TauCeti.KummerCoeff F m))
            v.toTensor w.toTensor) :=
      (modMTateTwistMulPairing_bil_toTensor F m a (b + c) u _).trans
        (congrArg (GradedMonoid.GMul.mul
            (A := fun n ↦ TensorPower (ZMod m) n (TauCeti.KummerCoeff F m)) u.toTensor)
          (modMTateTwistMulPairing_bil_toTensor F m b c v w))
    exact he1.trans ((congrArg (TensorPower.cast _ _ h) he2).trans
      ((TensorPower.mul_assoc u.toTensor v.toTensor w.toTensor).trans he3.symm))
  have hlhs :
      (modMTateTwistMulPairing F m (a + b) c).cup (2 * (a + b)) (2 * c)
          (evenMulVal F m x y) z =
        (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m (a + b + c))
          (congrArg (· + 2 * c) (two_mul_add_eq a b))).hom
          ((modMTateTwistMulPairing F m (a + b) c).cup (2 * a + 2 * b) (2 * c)
            ((modMTateTwistMulPairing F m a b).cup (2 * a) (2 * b) x y) z) :=
    cup_degreeCast_left (modMTateTwistMulPairing F m (a + b) c)
      (two_mul_add_eq a b) (2 * c) _ z
  have hrhs :
      (modMTateTwistMulPairing F m a (b + c)).cup (2 * a) (2 * (b + c))
          x (evenMulVal F m y z) =
        (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m (a + (b + c)))
          (congrArg (2 * a + ·) (two_mul_add_eq b c))).hom
          ((modMTateTwistMulPairing F m a (b + c)).cup (2 * a) (2 * b + 2 * c)
            x ((modMTateTwistMulPairing F m b c).cup (2 * b) (2 * c) y z)) :=
    cup_degreeCast_right (modMTateTwistMulPairing F m a (b + c))
      (2 * a) (two_mul_add_eq b c) x _
  have h2 : TauCeti.ContinuousCohomology.coeffMap e (2 * a + 2 * b + 2 * c)
      ((modMTateTwistMulPairing F m (a + b) c).cup (2 * a + 2 * b) (2 * c)
        ((modMTateTwistMulPairing F m a b).cup (2 * a) (2 * b) x y) z) =
      (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m (a + (b + c)))
        (Nat.add_assoc (2 * a) (2 * b) (2 * c)).symm).hom
        ((modMTateTwistMulPairing F m a (b + c)).cup (2 * a) (2 * b + 2 * c) x
          ((modMTateTwistMulPairing F m b c).cup (2 * b) (2 * c) y z)) := by
    rw [coeffMap_cup_eq_evenPostcomp]
    exact (modMTateTwistMulPairing F m a b).cup_assoc
      (evenPostcompPairing (modMTateTwistMulPairing F m (a + b) c) e)
      (modMTateTwistMulPairing F m b c) (modMTateTwistMulPairing F m a (b + c))
      hcoeff (2 * a) (2 * b) (2 * c) x y z
  have hL : evenMulVal F m (evenMulVal F m x y) z ≍
      ((modMTateTwistMulPairing F m (a + b) c).cup (2 * a + 2 * b) (2 * c)
        ((modMTateTwistMulPairing F m a b).cup (2 * a) (2 * b) x y) z) :=
    (TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq
      (two_mul_add_eq (a + b) c) _).trans
      ((heq_of_eq hlhs).trans
        (TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq
          (congrArg (· + 2 * c) (two_mul_add_eq a b)) _))
  have hR : evenMulVal F m x (evenMulVal F m y z) ≍
      ((modMTateTwistMulPairing F m a (b + c)).cup (2 * a) (2 * b + 2 * c) x
        ((modMTateTwistMulPairing F m b c).cup (2 * b) (2 * c) y z)) :=
    (TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq
      (two_mul_add_eq a (b + c)) _).trans
      ((heq_of_eq hrhs).trans
        (TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq
          (congrArg (2 * a + ·) (two_mul_add_eq b c)) _))
  exact hL.trans ((coeffMap_eqToHom_heq F m h _).symm.trans ((heq_of_eq h2).trans
    ((TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq
      (Nat.add_assoc (2 * a) (2 * b) (2 * c)).symm _).trans hR.symm)))

private theorem evenMul_comm_heq (m i j : ℕ) [NeZero m]
    (x : continuousCohomology (2 * i) (modMTateTwistRep F m i))
    (y : continuousCohomology (2 * j) (modMTateTwistRep F m j)) :
    evenMulVal F m x y ≍ evenMulVal F m y x := by
  refine (TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq
    (two_mul_add_eq i j) _).trans ?_
  rw [modMTateTwistMulPairing_cup_even_comm F m i j x y]
  refine (TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq
    (Nat.add_comm (2 * j) (2 * i)) _).trans ?_
  exact (coeffMap_eqToHom_heq F m (Nat.add_comm j i) _).trans
    (TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq
      (two_mul_add_eq j i) _).symm

private theorem evenModMTateGrade_heq {m n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {d : continuousCohomology (2 * n₁) (modMTateTwistRep F m n₁)}
    {e : continuousCohomology (2 * n₂) (modMTateTwistRep F m n₂)} (hval : d ≍ e) :
    (⟨d⟩ : EvenModMTateGrade F m n₁) ≍ (⟨e⟩ : EvenModMTateGrade F m n₂) := by
  subst hn; rw [eq_of_heq hval]

noncomputable instance instGMulEvenModMTateGrade (m : ℕ) :
    GradedMonoid.GMul (EvenModMTateGrade F m) :=
  ⟨fun x y ↦ ⟨evenMulVal F m x.val y.val⟩⟩

noncomputable instance instGOneEvenModMTateGrade (m : ℕ) :
    GradedMonoid.GOne (EvenModMTateGrade F m) :=
  ⟨⟨evenOneVal F m⟩⟩

/-- **Graded commutative ring structure** on
$i \mapsto H_{\mathrm{cont}}^{2i}(G_F, \mu_m^{\otimes i})$ ($m \ne 0$), turning
`EvenModMGaloisCohomologyRing F m` into an associative unital commutative ring. -/
noncomputable instance instGCommRingEvenModMTateGrade (m : ℕ) [NeZero m] :
    DirectSum.GCommRing (EvenModMTateGrade F m) where
  __ := instGMulEvenModMTateGrade F m
  __ := instGOneEvenModMTateGrade F m
  one_mul := fun ⟨i, x⟩ ↦ by
    exact Sigma.ext (Nat.zero_add i)
      (evenModMTateGrade_heq F (Nat.zero_add i) (evenOneVal_mul_heq F m i x.val))
  mul_one := fun ⟨i, x⟩ ↦ by
    exact Sigma.ext (Nat.add_zero i)
      (evenModMTateGrade_heq F (Nat.add_zero i) (evenMul_oneVal_heq F m i x.val))
  mul_assoc := fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦ by
    exact Sigma.ext (Nat.add_assoc a b c)
      (evenModMTateGrade_heq F (Nat.add_assoc a b c)
        (evenMul_assoc_heq F m a b c x.val y.val z.val))
  mul_comm := fun ⟨i, x⟩ ⟨j, y⟩ ↦ by
    exact Sigma.ext (Nat.add_comm i j)
      (evenModMTateGrade_heq F (Nat.add_comm i j) (evenMul_comm_heq F m i j x.val y.val))
  mul_zero {i j} x := EvenModMTateGrade.ext (by
    change (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m (i + j))
        (two_mul_add_eq i j)).hom
      (((modMTateTwistMulPairing F m i j).cup (2 * i) (2 * j)) x.val 0) = 0
    rw [map_zero, map_zero])
  zero_mul {i j} y := EvenModMTateGrade.ext (by
    change (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m (i + j))
        (two_mul_add_eq i j)).hom
      (((modMTateTwistMulPairing F m i j).cup (2 * i) (2 * j)) 0 y.val) = 0
    rw [map_zero, LinearMap.zero_apply, map_zero])
  mul_add {i j} x y z := EvenModMTateGrade.ext (by
    change (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m (i + j))
        (two_mul_add_eq i j)).hom
      ((modMTateTwistMulPairing F m i j).cup (2 * i) (2 * j) x.val (y.val + z.val)) = _
    rw [map_add]
    exact (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m (i + j))
      (two_mul_add_eq i j)).hom.hom.toLinearMap.map_add _ _)
  add_mul {i j} x y z := EvenModMTateGrade.ext (by
    change (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m (i + j))
        (two_mul_add_eq i j)).hom
      ((modMTateTwistMulPairing F m i j).cup (2 * i) (2 * j) (x.val + y.val) z.val) = _
    rw [map_add, LinearMap.add_apply]
    exact (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F m (i + j))
      (two_mul_add_eq i j)).hom.hom.toLinearMap.map_add _ _)
  natCast k := ⟨k • evenOneVal F m⟩
  natCast_zero := EvenModMTateGrade.ext (zero_nsmul _)
  natCast_succ k := EvenModMTateGrade.ext (succ_nsmul _ k)
  intCast k := ⟨k • evenOneVal F m⟩
  intCast_ofNat k := EvenModMTateGrade.ext (natCast_zsmul _ k)
  intCast_negSucc_ofNat k := EvenModMTateGrade.ext (negSucc_zsmul _ k)

/-- Nominal wrapper for $p$-adic even-degree classes in
`PadicTateCohomologyClass F p i (2 * i)`, isolating `DirectSum.GCommRing` instances on degree $0$
from `PadicTateCohomologyClass F p 0 0`. -/
@[ext] structure EvenPadicTateGrade (p : ℕ) [NeZero p] (i : ℕ) : Type u where
  /-- Underlying $p$-adic class in $\varprojlim_r H_{\mathrm{cont}}^{2i}(G_F,
  \mu_{p^r}^{\otimes i})$. -/
  val : PadicTateCohomologyClass F p i (2 * i)

namespace EvenPadicTateGrade

variable {F}

noncomputable instance instZero (p : ℕ) [NeZero p] (i : ℕ) :
    Zero (EvenPadicTateGrade F p i) := ⟨⟨0⟩⟩

noncomputable instance instAdd (p : ℕ) [NeZero p] (i : ℕ) :
    Add (EvenPadicTateGrade F p i) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

noncomputable instance instNeg (p : ℕ) [NeZero p] (i : ℕ) :
    Neg (EvenPadicTateGrade F p i) := ⟨fun x ↦ ⟨-x.val⟩⟩

noncomputable instance instSub (p : ℕ) [NeZero p] (i : ℕ) :
    Sub (EvenPadicTateGrade F p i) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

noncomputable instance instSMulNat (p : ℕ) [NeZero p] (i : ℕ) :
    SMul ℕ (EvenPadicTateGrade F p i) := ⟨fun k x ↦ ⟨k • x.val⟩⟩

noncomputable instance instSMulInt (p : ℕ) [NeZero p] (i : ℕ) :
    SMul ℤ (EvenPadicTateGrade F p i) := ⟨fun k x ↦ ⟨k • x.val⟩⟩

@[simp, grind =] theorem val_zero (p : ℕ) [NeZero p] (i : ℕ) :
    (0 : EvenPadicTateGrade F p i).val = 0 := rfl

@[simp, grind =] theorem val_add {p : ℕ} [NeZero p] {i : ℕ}
    (x y : EvenPadicTateGrade F p i) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem val_neg {p : ℕ} [NeZero p] {i : ℕ}
    (x : EvenPadicTateGrade F p i) : (-x).val = -x.val := rfl

@[simp, grind =] theorem val_sub {p : ℕ} [NeZero p] {i : ℕ}
    (x y : EvenPadicTateGrade F p i) : (x - y).val = x.val - y.val := rfl

@[simp, grind =] theorem val_nsmul {p : ℕ} [NeZero p] {i : ℕ} (k : ℕ)
    (x : EvenPadicTateGrade F p i) : (k • x).val = k • x.val := rfl

@[simp, grind =] theorem val_zsmul {p : ℕ} [NeZero p] {i : ℕ} (k : ℤ)
    (x : EvenPadicTateGrade F p i) : (k • x).val = k • x.val := rfl

noncomputable instance instAddCommGroup (p : ℕ) [NeZero p] (i : ℕ) :
    AddCommGroup (EvenPadicTateGrade F p i) where
  add_assoc _ _ _ := EvenPadicTateGrade.ext (add_assoc _ _ _)
  zero_add _ := EvenPadicTateGrade.ext (zero_add _)
  add_zero _ := EvenPadicTateGrade.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := EvenPadicTateGrade.ext (zero_nsmul _)
  nsmul_succ c x := EvenPadicTateGrade.ext (succ_nsmul x.val c)
  zsmul := (· • ·)
  zsmul_zero' _ := EvenPadicTateGrade.ext (zero_zsmul _)
  zsmul_succ' c x := EvenPadicTateGrade.ext (SubNegMonoid.zsmul_succ' c x.val)
  zsmul_neg' c x := EvenPadicTateGrade.ext (by
    change (Int.negSucc c) • x.val = -(((c + 1 : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel _ := EvenPadicTateGrade.ext (neg_add_cancel _)
  add_comm _ _ := EvenPadicTateGrade.ext (add_comm _ _)
  sub_eq_add_neg _ _ := EvenPadicTateGrade.ext (sub_eq_add_neg _ _)

end EvenPadicTateGrade

/-- The **even-degree $p$-adic continuous Tate cohomology ring**
$\bigoplus_{i \in \mathbb{N}} \varprojlim_r H_{\mathrm{cont}}^{2i}(G_F, \mu_{p^r}^{\otimes i})$. -/
abbrev EvenPadicTateCohomologyRing (p : ℕ) [NeZero p] : Type u :=
  ⨁ i : ℕ, EvenPadicTateGrade F p i

private theorem coe_zeroIso_hom_evenOneVal (m : ℕ) :
    ((_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom
      (evenOneVal F m)).val =
      (ModMTateTwist.tprod F Fin.elim0 : (modMTateTwistRep F m 0).V) := by
  let u₀ : (modMTateTwistRep F m 0).V := ModMTateTwist.tprod F Fin.elim0
  exact TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass u₀
    (fun g ↦ modMTateTwist_zero_smul F m g u₀)

private theorem padicTateCohomologyProj_evenOneVal {p : ℕ} [NeZero p] {r s : ℕ} (hrs : r ≤ s) :
    padicTateCohomologyProj F 0 0 hrs (evenOneVal F (p ^ s)) = evenOneVal F (p ^ r) := by
  have hinj : Function.Injective
      (_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F (p ^ r) 0)).hom :=
    (ConcreteCategory.bijective_of_isIso
      (_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F (p ^ r) 0)).hom).1
  apply hinj; apply Subtype.ext
  have hc :
      ((_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F (p ^ r) 0)).hom
        (padicTateCohomologyProj F 0 0 hrs (evenOneVal F (p ^ s)))).val =
      (modMTateTwistPowTransition F (p := p) 0 hrs).hom
        (((_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F (p ^ s) 0)).hom
          (evenOneVal F (p ^ s))).val) := by
    rw [padicTateCohomologyProj_def]
    exact congrArg (fun f : continuousCohomology 0 (modMTateTwistRep F (p ^ s) 0) ⟶
        TopRep.invariants (modMTateTwistRep F (p ^ r) 0) ↦ (f (evenOneVal F (p ^ s))).val)
      (TauCeti.ContinuousCohomology.coeffMap_comp_zeroIso_hom
        (modMTateTwistPowTransition F (p := p) 0 hrs))
  rw [hc, coe_zeroIso_hom_evenOneVal, coe_zeroIso_hom_evenOneVal]
  have h1 : (modMTateTwistPowTransition F (p := p) 0 hrs).hom
      (ModMTateTwist.tprod F Fin.elim0 : (modMTateTwistRep F (p ^ s) 0).V) =
      (ModMTateTwist.tprod F Fin.elim0 : (modMTateTwistRep F (p ^ r) 0).V) := by
    have hsm := modMTateTwistPowTransition_hom_smul_tprod F (p := p) 0 hrs 1 Fin.elim0
    rw [one_smul, map_one, one_smul] at hsm
    refine hsm.trans ?_
    congr 1; funext i; exact Fin.elim0 i
  exact h1

private theorem padicTateCohomologyProj_degreeCast {p : ℕ} [NeZero p] {n k₁ k₂ : ℕ}
    (h : k₁ = k₂) {r s : ℕ} (hrs : r ≤ s)
    (c : continuousCohomology k₁ (modMTateTwistRep F (p ^ s) n)) :
    padicTateCohomologyProj F n k₂ hrs
        ((TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F (p ^ s) n) h).hom c) =
      (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F (p ^ r) n) h).hom
        (padicTateCohomologyProj F n k₁ hrs c) := by
  have hnat := congrArg (fun f : continuousCohomology k₁ (modMTateTwistRep F (p ^ s) n) ⟶
      continuousCohomology k₂ (modMTateTwistRep F (p ^ r) n) ↦ f c)
    (TauCeti.ContinuousCohomology.degreeCast_naturality
      (fun k ↦ TauCeti.ContinuousCohomology.coeffMap
        (modMTateTwistPowTransition F (p := p) n hrs) k) h)
  exact hnat.symm

private theorem evenPadicTateGrade_heq {p : ℕ} [NeZero p] {n₁ n₂ : ℕ}
    (hn : n₁ = n₂) {x : PadicTateCohomologyClass F p n₁ (2 * n₁)}
    {y : PadicTateCohomologyClass F p n₂ (2 * n₂)}
    (hproj : ∀ r : ℕ, x.proj r ≍ y.proj r) :
    (⟨x⟩ : EvenPadicTateGrade F p n₁) ≍ (⟨y⟩ : EvenPadicTateGrade F p n₂) := by
  subst hn; congr 1; apply PadicTateCohomologyClass.ext; intro r; exact eq_of_heq (hproj r)

noncomputable instance instGMulEvenPadicTateGrade (p : ℕ) [NeZero p] :
    GradedMonoid.GMul (EvenPadicTateGrade F p) where
  mul {i j} x y :=
    ⟨{ proj r := evenMulVal F (p ^ r) (x.val.proj r) (y.val.proj r)
       compat r s hrs := by
         change padicTateCohomologyProj F (i + j) (2 * (i + j)) hrs
             ((TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F (p ^ s) (i + j))
               (two_mul_add_eq i j)).hom
               ((modMTateTwistMulPairing F (p ^ s) i j).cup (2 * i) (2 * j)
                 (x.val.proj s) (y.val.proj s))) = _
         rw [padicTateCohomologyProj_degreeCast, padicTateCohomologyProj_mulPairing,
           x.val.compat hrs, y.val.compat hrs]
         rfl }⟩

noncomputable instance instGOneEvenPadicTateGrade (p : ℕ) [NeZero p] :
    GradedMonoid.GOne (EvenPadicTateGrade F p) where
  one :=
    ⟨{ proj r := evenOneVal F (p ^ r)
       compat r s hrs := by exact padicTateCohomologyProj_evenOneVal F hrs }⟩

/-- **Graded commutative ring structure** on
$i \mapsto \varprojlim_r H_{\mathrm{cont}}^{2i}(G_F, \mu_{p^r}^{\otimes i})$ ($p \ne 0$), turning
`EvenPadicTateCohomologyRing F p` into an associative unital commutative ring. -/
noncomputable instance instGCommRingEvenPadicTateGrade (p : ℕ) [NeZero p] :
    DirectSum.GCommRing (EvenPadicTateGrade F p) where
  __ := instGMulEvenPadicTateGrade F p
  __ := instGOneEvenPadicTateGrade F p
  one_mul := fun ⟨i, x⟩ ↦ by
    exact Sigma.ext (Nat.zero_add i)
      (evenPadicTateGrade_heq F (Nat.zero_add i)
        fun r ↦ evenOneVal_mul_heq F (p ^ r) i (x.val.proj r))
  mul_one := fun ⟨i, x⟩ ↦ by
    exact Sigma.ext (Nat.add_zero i)
      (evenPadicTateGrade_heq F (Nat.add_zero i)
        fun r ↦ evenMul_oneVal_heq F (p ^ r) i (x.val.proj r))
  mul_assoc := fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦ by
    exact Sigma.ext (Nat.add_assoc a b c)
      (evenPadicTateGrade_heq F (Nat.add_assoc a b c) fun r ↦
        evenMul_assoc_heq F (p ^ r) a b c (x.val.proj r) (y.val.proj r) (z.val.proj r))
  mul_comm := fun ⟨i, x⟩ ⟨j, y⟩ ↦ by
    exact Sigma.ext (Nat.add_comm i j)
      (evenPadicTateGrade_heq F (Nat.add_comm i j) fun r ↦
        evenMul_comm_heq F (p ^ r) i j (x.val.proj r) (y.val.proj r))
  mul_zero {i j} x := EvenPadicTateGrade.ext <| PadicTateCohomologyClass.ext fun r ↦ by
    change evenMulVal F (p ^ r) (x.val.proj r) 0 = 0
    dsimp only [evenMulVal]
    rw [map_zero, map_zero]
  zero_mul {i j} y := EvenPadicTateGrade.ext <| PadicTateCohomologyClass.ext fun r ↦ by
    change evenMulVal F (p ^ r) 0 (y.val.proj r) = 0
    dsimp only [evenMulVal]
    rw [map_zero, LinearMap.zero_apply, map_zero]
  mul_add {i j} x y z := EvenPadicTateGrade.ext <| PadicTateCohomologyClass.ext fun r ↦ by
    change evenMulVal F (p ^ r) (x.val.proj r) (y.val.proj r + z.val.proj r) =
      evenMulVal F (p ^ r) (x.val.proj r) (y.val.proj r) +
        evenMulVal F (p ^ r) (x.val.proj r) (z.val.proj r)
    dsimp only [evenMulVal]
    rw [map_add]
    exact (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F (p ^ r) (i + j))
      (two_mul_add_eq i j)).hom.hom.toLinearMap.map_add _ _
  add_mul {i j} x y z := EvenPadicTateGrade.ext <| PadicTateCohomologyClass.ext fun r ↦ by
    change evenMulVal F (p ^ r) (x.val.proj r + y.val.proj r) (z.val.proj r) =
      evenMulVal F (p ^ r) (x.val.proj r) (z.val.proj r) +
        evenMulVal F (p ^ r) (y.val.proj r) (z.val.proj r)
    dsimp only [evenMulVal]
    rw [map_add, LinearMap.add_apply]
    exact (TauCeti.ContinuousCohomology.degreeCast (modMTateTwistRep F (p ^ r) (i + j))
      (two_mul_add_eq i j)).hom.hom.toLinearMap.map_add _ _
  natCast k :=
    ⟨{ proj r := k • evenOneVal F (p ^ r)
       compat r s hrs := by
         rw [map_nsmul]
         change k • padicTateCohomologyProj F 0 0 hrs (evenOneVal F (p ^ s)) =
           k • evenOneVal F (p ^ r)
         rw [padicTateCohomologyProj_evenOneVal] }⟩
  natCast_zero := EvenPadicTateGrade.ext <| PadicTateCohomologyClass.ext fun _ ↦ zero_nsmul _
  natCast_succ k := EvenPadicTateGrade.ext <| PadicTateCohomologyClass.ext fun _ ↦ succ_nsmul _ k
  intCast k :=
    ⟨{ proj r := k • evenOneVal F (p ^ r)
       compat r s hrs := by
         rw [map_zsmul]
         change k • padicTateCohomologyProj F 0 0 hrs (evenOneVal F (p ^ s)) =
           k • evenOneVal F (p ^ r)
         rw [padicTateCohomologyProj_evenOneVal] }⟩
  intCast_ofNat k :=
    EvenPadicTateGrade.ext <| PadicTateCohomologyClass.ext fun _ ↦ natCast_zsmul _ k
  intCast_negSucc_ofNat k :=
    EvenPadicTateGrade.ext <| PadicTateCohomologyClass.ext fun _ ↦ negSucc_zsmul _ k

/-- Level-$r$ projection ring homomorphism
`EvenPadicTateCohomologyRing F p →+* EvenModMGaloisCohomologyRing F (p ^ r)`. -/
noncomputable def evenPadicTateProjRingHom (p : ℕ) [NeZero p] (r : ℕ) :
    EvenPadicTateCohomologyRing F p →+* EvenModMGaloisCohomologyRing F (p ^ r) :=
  DirectSum.toSemiring
    (fun i ↦
      { toFun x := DirectSum.of (EvenModMTateGrade F (p ^ r)) i ⟨x.val.proj r⟩
        map_zero' := by
          change DirectSum.of (EvenModMTateGrade F (p ^ r)) i
            (0 : EvenModMTateGrade F (p ^ r) i) = 0
          exact map_zero _
        map_add' x y := by
          change DirectSum.of (EvenModMTateGrade F (p ^ r)) i
            ((⟨x.val.proj r⟩ : EvenModMTateGrade F (p ^ r) i) + ⟨y.val.proj r⟩) = _
          exact map_add _ _ _ })
    (by
      change DirectSum.of (EvenModMTateGrade F (p ^ r)) 0
        (1 : EvenModMTateGrade F (p ^ r) 0) = 1
      exact DirectSum.of_zero_one (EvenModMTateGrade F (p ^ r)))
    (fun {i j} x y ↦ by
      change DirectSum.of (EvenModMTateGrade F (p ^ r)) (i + j)
        (GradedMonoid.GMul.mul (⟨x.val.proj r⟩ : EvenModMTateGrade F (p ^ r) i)
          (⟨y.val.proj r⟩ : EvenModMTateGrade F (p ^ r) j)) =
        DirectSum.of (EvenModMTateGrade F (p ^ r)) i ⟨x.val.proj r⟩ *
          DirectSum.of (EvenModMTateGrade F (p ^ r)) j ⟨y.val.proj r⟩
      exact (DirectSum.of_mul_of _ _).symm)

@[simp, grind =] theorem evenPadicTateProjRingHom_of (p : ℕ) [NeZero p] (r i : ℕ)
    (x : EvenPadicTateGrade F p i) :
    evenPadicTateProjRingHom F p r (DirectSum.of (EvenPadicTateGrade F p) i x) =
      DirectSum.of (EvenModMTateGrade F (p ^ r)) i ⟨x.val.proj r⟩ :=
  DirectSum.toSemiring_of _ _ _ _ _

end EvenTateCohomologyRing

/-! ### 2. Graded and $p$-Adic Splitting-Principle Chern Classes -/

section GradedCommutative

variable {A : ℕ → Type*} [∀ i, AddCommGroup (A i)] [DirectSum.GCommRing A]

omit [DirectSum.GCommRing A] in
private theorem directSum_of_cast {i j : ℕ} (h : i = j) (a : A i) :
    DirectSum.of A i a = DirectSum.of A j (cast (congrArg A h) a) := by
  subst h; rfl

private theorem prod_of_degree_eq {ι : Type*} (t : Finset ι) {d : ℕ} (f : ι → A d) :
    ∃ a : A (t.card * d), ∏ j ∈ t, DirectSum.of A d (f j) = DirectSum.of A (t.card * d) a := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h0 : 0 = (∅ : Finset ι).card * d := by simp
    refine ⟨cast (congrArg A h0) (1 : A 0), ?_⟩
    rw [Finset.prod_empty, ← DirectSum.of_zero_one (A := A)]
    exact directSum_of_cast h0 (1 : A 0)
  | @insert j s hjs ih =>
    obtain ⟨a, ha⟩ := ih
    rw [Finset.prod_insert hjs, ha, DirectSum.of_mul_of]
    have hdeg : d + s.card * d = (insert j s).card * d := by
      rw [Finset.card_insert_of_notMem hjs, add_mul, one_mul, add_comm]
    exact ⟨cast (congrArg A hdeg) (GradedMonoid.GMul.mul (f j) a), directSum_of_cast hdeg _⟩

/-- The homogeneous $i$-th splitting Chern class $c_i(x) \in A(i \cdot d)$ attached to degree-$d$
Chern roots $x : \mathrm{Fin}\,N \to A(d)$ in a graded commutative ring
$A = \bigoplus_{k \in \mathbb{N}} A(k)$. -/
noncomputable def gradedSplittingChernClass {N d : ℕ} (x : Fin N → A d) (i : ℕ) : A (i * d) :=
  (chernClass (fun j ↦ DirectSum.of A d (x j)) i) (i * d)

/-- Direct-sum embedding of `gradedSplittingChernClass x i` equals the total-ring
`AlgebraicTopology.chernClass` of the degree-$d$ roots. -/
theorem directSum_of_gradedSplittingChernClass {N d : ℕ} (x : Fin N → A d) (i : ℕ) :
    DirectSum.of A (i * d) (gradedSplittingChernClass x i) =
      chernClass (fun j ↦ DirectSum.of A d (x j)) i := by
  classical
  have hmem : ∃ c : A (i * d),
      chernClass (fun j ↦ DirectSum.of A d (x j)) i = DirectSum.of A (i * d) c := by
    rw [chernClass_eq_sum_powersetCard]
    refine Finset.sum_induction _
      (fun u ↦ ∃ c : A (i * d), u = DirectSum.of A (i * d) c)
      (fun _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, by rw [hc₁, hc₂, map_add]⟩)
      ⟨0, by simp⟩ fun t ht ↦ ?_
    have hcard : t.card = i := (Finset.mem_powersetCard.mp ht).2
    subst hcard; exact prod_of_degree_eq t x
  obtain ⟨c, hc⟩ := hmem
  have hval : gradedSplittingChernClass x i = c := by
    rw [gradedSplittingChernClass, hc, DirectSum.of_eq_same]
  rw [hval, hc]

/-- Degree-$0$ normalization of `gradedSplittingChernClass`: $c_0(x) = 1$ in `A`. -/
@[simp, grind =] theorem gradedSplittingChernClass_zero {N d : ℕ} (x : Fin N → A d) :
    DirectSum.of A (0 * d) (gradedSplittingChernClass x 0) = 1 := by
  rw [directSum_of_gradedSplittingChernClass, chernClass_zero]

/-- Vanishing of `gradedSplittingChernClass` in degrees $i > N$ above the rank. -/
theorem gradedSplittingChernClass_eq_zero_of_lt {N d : ℕ} (x : Fin N → A d) {i : ℕ}
    (hi : N < i) : gradedSplittingChernClass x i = 0 := by
  rw [gradedSplittingChernClass, chernClass_eq_zero_of_card_lt _ (by simpa using hi),
    DirectSum.zero_apply]

/-- **Whitney sum multiplicativity** for `gradedSplittingChernClass` in a graded commutative
ring. -/
theorem gradedSplittingChernClass_whitneySum {N₁ N₂ d : ℕ} (x : Fin N₁ → A d) (y : Fin N₂ → A d)
    (m : ℕ) :
    DirectSum.of A (m * d) (gradedSplittingChernClass (Sum.elim x y ∘ finSumFinEquiv.symm) m) =
      ∑ p ∈ Finset.antidiagonal m,
        DirectSum.of A (p.1 * d) (gradedSplittingChernClass x p.1) *
          DirectSum.of A (p.2 * d) (gradedSplittingChernClass y p.2) := by
  rw [directSum_of_gradedSplittingChernClass]
  have hcomp : (fun j ↦ DirectSum.of A d ((Sum.elim x y ∘ finSumFinEquiv.symm) j)) =
      Sum.elim (fun i ↦ DirectSum.of A d (x i)) (fun j ↦ DirectSum.of A d (y j)) ∘
        finSumFinEquiv.symm := by
    ext k; obtain ⟨a | b, hk⟩ := Equiv.surjective finSumFinEquiv k <;> (subst hk; simp)
  rw [hcomp, chernClass_comp_equiv finSumFinEquiv.symm, chernClass_sumElim]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [directSum_of_gradedSplittingChernClass, directSum_of_gradedSplittingChernClass]

end GradedCommutative

section GaloisSplittingChern

variable (F : Type u) [Field F]

/-- The $i$-th splitting Chern class in $H_{\mathrm{cont}}^{2i}(G_F, \mu_m^{\otimes i})$
($m \ne 0$) associated to a tuple of degree-$2$ Chern roots
$x : \mathrm{Fin}\,N \to H_{\mathrm{cont}}^2(G_F, \mu_m^{\otimes 1})$. -/
noncomputable def modMGaloisSplittingChernClass {m N : ℕ} [NeZero m]
    (x : Fin N → continuousCohomology 2 (modMTateTwistRep F m 1)) (i : ℕ) :
    continuousCohomology (2 * i) (modMTateTwistRep F m i) :=
  (cast (congrArg (EvenModMTateGrade F m) (Nat.mul_one i))
    (gradedSplittingChernClass (fun j ↦ (⟨x j⟩ : EvenModMTateGrade F m 1)) i)).val

/-- Direct-sum embedding of `modMGaloisSplittingChernClass` into `EvenModMGaloisCohomologyRing`
equals `AlgebraicTopology.chernClass` of the degree-$1$ graded roots. -/
theorem directSum_of_modMGaloisSplittingChernClass {m N : ℕ} [NeZero m]
    (x : Fin N → continuousCohomology 2 (modMTateTwistRep F m 1)) (i : ℕ) :
    DirectSum.of (EvenModMTateGrade F m) i ⟨modMGaloisSplittingChernClass F x i⟩ =
      chernClass (fun j ↦ DirectSum.of (EvenModMTateGrade F m) 1 ⟨x j⟩) i := by
  have hcast :
      DirectSum.of (EvenModMTateGrade F m) i ⟨modMGaloisSplittingChernClass F x i⟩ =
        DirectSum.of (EvenModMTateGrade F m) (i * 1)
          (gradedSplittingChernClass (fun j ↦ (⟨x j⟩ : EvenModMTateGrade F m 1)) i) := by
    symm
    exact directSum_of_cast (Nat.mul_one i) _
  exact hcast.trans (directSum_of_gradedSplittingChernClass
    (fun j ↦ (⟨x j⟩ : EvenModMTateGrade F m 1)) i)

/-- Degree-$0$ normalization of `modMGaloisSplittingChernClass`: $c_0(x) = 1$ (`evenOneVal`). -/
@[simp, grind =] theorem modMGaloisSplittingChernClass_zero {m N : ℕ} [NeZero m]
    (x : Fin N → continuousCohomology 2 (modMTateTwistRep F m 1)) :
    modMGaloisSplittingChernClass F x 0 =
      evenOneVal F m := by
  have h := directSum_of_modMGaloisSplittingChernClass F x 0
  rw [chernClass_zero, ← DirectSum.of_zero_one] at h
  have h1 : (⟨modMGaloisSplittingChernClass F x 0⟩ : EvenModMTateGrade F m 0) = 1 :=
    DirectSum.of_injective 0 h
  exact congrArg EvenModMTateGrade.val h1

/-- Vanishing of `modMGaloisSplittingChernClass` in degrees $i > N$ above the rank. -/
theorem modMGaloisSplittingChernClass_eq_zero_of_lt {m N : ℕ} [NeZero m]
    (x : Fin N → continuousCohomology 2 (modMTateTwistRep F m 1)) {i : ℕ} (hi : N < i) :
    modMGaloisSplittingChernClass F x i = 0 := by
  have h := directSum_of_modMGaloisSplittingChernClass F x i
  rw [chernClass_eq_zero_of_card_lt _ (by simpa using hi)] at h
  have h0 : (⟨modMGaloisSplittingChernClass F x i⟩ : EvenModMTateGrade F m i) = 0 :=
    DirectSum.of_injective i (h.trans (map_zero (DirectSum.of (EvenModMTateGrade F m) i)).symm)
  exact congrArg EvenModMTateGrade.val h0

/-- **Mod-$m$ Galois-cohomology Whitney sum multiplicativity** in the even-degree cup ring
`EvenModMGaloisCohomologyRing F m`. -/
theorem modMGaloisSplittingChernClass_whitneySum {m N₁ N₂ : ℕ} [NeZero m]
    (x : Fin N₁ → continuousCohomology 2 (modMTateTwistRep F m 1))
    (y : Fin N₂ → continuousCohomology 2 (modMTateTwistRep F m 1)) (k : ℕ) :
    DirectSum.of (EvenModMTateGrade F m) k
        ⟨modMGaloisSplittingChernClass F (Sum.elim x y ∘ finSumFinEquiv.symm) k⟩ =
      ∑ p ∈ Finset.antidiagonal k,
        DirectSum.of (EvenModMTateGrade F m) p.1 ⟨modMGaloisSplittingChernClass F x p.1⟩ *
          DirectSum.of (EvenModMTateGrade F m) p.2 ⟨modMGaloisSplittingChernClass F y p.2⟩ := by
  rw [directSum_of_modMGaloisSplittingChernClass]
  have hcomp : (fun j ↦ DirectSum.of (EvenModMTateGrade F m) 1
      ⟨(Sum.elim x y ∘ finSumFinEquiv.symm) j⟩) =
      Sum.elim (fun a ↦ DirectSum.of (EvenModMTateGrade F m) 1 ⟨x a⟩)
        (fun b ↦ DirectSum.of (EvenModMTateGrade F m) 1 ⟨y b⟩) ∘ finSumFinEquiv.symm := by
    ext j; obtain ⟨a | b, hj⟩ := Equiv.surjective finSumFinEquiv j <;> (subst hj; simp)
  rw [hcomp, chernClass_comp_equiv finSumFinEquiv.symm, chernClass_sumElim]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [directSum_of_modMGaloisSplittingChernClass, directSum_of_modMGaloisSplittingChernClass]

/-- The $i$-th splitting Chern class in the $p$-adic continuous Tate cohomology group
`PadicTateCohomologyClass F p i (2 * i)` associated to degree-$2$ classes
$x : \mathrm{Fin}\,N \to \mathrm{PadicTateCohomologyClass}\,F\,p\,1\,2$. -/
noncomputable def padicTateSplittingChernClass {p N : ℕ} [NeZero p]
    (x : Fin N → PadicTateCohomologyClass F p 1 2) (i : ℕ) :
    PadicTateCohomologyClass F p i (2 * i) :=
  (cast (congrArg (EvenPadicTateGrade F p) (Nat.mul_one i))
    (gradedSplittingChernClass (fun j ↦ (⟨x j⟩ : EvenPadicTateGrade F p 1)) i)).val

/-- Direct-sum embedding of `padicTateSplittingChernClass` into `EvenPadicTateCohomologyRing`
equals `AlgebraicTopology.chernClass` of the degree-$1$ graded roots. -/
theorem directSum_of_padicTateSplittingChernClass {p N : ℕ} [NeZero p]
    (x : Fin N → PadicTateCohomologyClass F p 1 2) (i : ℕ) :
    DirectSum.of (EvenPadicTateGrade F p) i ⟨padicTateSplittingChernClass F x i⟩ =
      chernClass (fun j ↦ DirectSum.of (EvenPadicTateGrade F p) 1 ⟨x j⟩) i := by
  have hcast :
      DirectSum.of (EvenPadicTateGrade F p) i ⟨padicTateSplittingChernClass F x i⟩ =
        DirectSum.of (EvenPadicTateGrade F p) (i * 1)
          (gradedSplittingChernClass (fun j ↦ (⟨x j⟩ : EvenPadicTateGrade F p 1)) i) := by
    symm; exact directSum_of_cast (Nat.mul_one i) _
  exact hcast.trans (directSum_of_gradedSplittingChernClass
    (fun j ↦ (⟨x j⟩ : EvenPadicTateGrade F p 1)) i)

/-- Degree-$0$ normalization of `padicTateSplittingChernClass`: $c_0(x) = 1$. -/
@[simp, grind =] theorem padicTateSplittingChernClass_zero {p N : ℕ} [NeZero p]
    (x : Fin N → PadicTateCohomologyClass F p 1 2) :
    padicTateSplittingChernClass F x 0 =
      (1 : EvenPadicTateGrade F p 0).val := by
  have h := directSum_of_padicTateSplittingChernClass F x 0
  rw [chernClass_zero, ← DirectSum.of_zero_one] at h
  have h1 : (⟨padicTateSplittingChernClass F x 0⟩ : EvenPadicTateGrade F p 0) = 1 :=
    DirectSum.of_injective 0 h
  exact congrArg EvenPadicTateGrade.val h1

/-- Vanishing of `padicTateSplittingChernClass` in degrees $i > N$ above the rank. -/
theorem padicTateSplittingChernClass_eq_zero_of_lt {p N : ℕ} [NeZero p]
    (x : Fin N → PadicTateCohomologyClass F p 1 2) {i : ℕ} (hi : N < i) :
    padicTateSplittingChernClass F x i = 0 := by
  have h := directSum_of_padicTateSplittingChernClass F x i
  rw [chernClass_eq_zero_of_card_lt _ (by simpa using hi)] at h
  have h0 : (⟨padicTateSplittingChernClass F x i⟩ : EvenPadicTateGrade F p i) = 0 :=
    DirectSum.of_injective i (h.trans (map_zero (DirectSum.of (EvenPadicTateGrade F p) i)).symm)
  exact congrArg EvenPadicTateGrade.val h0

/-- **Level-$r$ projection compatibility of $p$-adic even-degree splitting Chern classes**:
the level-$r$ projection of $c_i(x)$ equals $c_i(x_r)$ in $H_{\mathrm{cont}}^{2i}(G_F,
\mu_{p^r}^{\otimes i})$. -/
theorem padicTateSplittingChernClass_proj {p N : ℕ} [NeZero p]
    (x : Fin N → PadicTateCohomologyClass F p 1 2) (r i : ℕ) :
    (padicTateSplittingChernClass F x i).proj r =
      modMGaloisSplittingChernClass F (fun j ↦ (x j).proj r) i := by
  have hmap := map_chernClass (evenPadicTateProjRingHom F p r)
    (fun j ↦ DirectSum.of (EvenPadicTateGrade F p) 1 ⟨x j⟩) i
  rw [← directSum_of_padicTateSplittingChernClass, evenPadicTateProjRingHom_of] at hmap
  have hcomp :
      (evenPadicTateProjRingHom F p r ∘
          fun j ↦ DirectSum.of (EvenPadicTateGrade F p) 1 ⟨x j⟩) =
        fun j ↦ DirectSum.of (EvenModMTateGrade F (p ^ r)) 1 ⟨(x j).proj r⟩ := by
    ext j; simp
  rw [hcomp, ← directSum_of_modMGaloisSplittingChernClass] at hmap
  exact congrArg EvenModMTateGrade.val (DirectSum.of_injective i hmap)

/-- **$p$-adic Tate-cohomology Whitney sum multiplicativity** in `EvenPadicTateCohomologyRing F p`.
-/
theorem padicTateSplittingChernClass_whitneySum {p N₁ N₂ : ℕ} [NeZero p]
    (x : Fin N₁ → PadicTateCohomologyClass F p 1 2)
    (y : Fin N₂ → PadicTateCohomologyClass F p 1 2) (k : ℕ) :
    DirectSum.of (EvenPadicTateGrade F p) k
        ⟨padicTateSplittingChernClass F (Sum.elim x y ∘ finSumFinEquiv.symm) k⟩ =
      ∑ q ∈ Finset.antidiagonal k,
        DirectSum.of (EvenPadicTateGrade F p) q.1 ⟨padicTateSplittingChernClass F x q.1⟩ *
          DirectSum.of (EvenPadicTateGrade F p) q.2 ⟨padicTateSplittingChernClass F y q.2⟩ := by
  rw [directSum_of_padicTateSplittingChernClass]
  have hcomp : (fun j ↦ DirectSum.of (EvenPadicTateGrade F p) 1
      ⟨(Sum.elim x y ∘ finSumFinEquiv.symm) j⟩) =
      Sum.elim (fun a ↦ DirectSum.of (EvenPadicTateGrade F p) 1 ⟨x a⟩)
        (fun b ↦ DirectSum.of (EvenPadicTateGrade F p) 1 ⟨y b⟩) ∘ finSumFinEquiv.symm := by
    ext j; obtain ⟨a | b, hj⟩ := Equiv.surjective finSumFinEquiv j <;> (subst hj; simp)
  rw [hcomp, chernClass_comp_equiv finSumFinEquiv.symm, chernClass_sumElim]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [directSum_of_padicTateSplittingChernClass, directSum_of_padicTateSplittingChernClass]

end GaloisSplittingChern

/-! ### 3. Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness for `EvenPadicTateCohomologyRing`: the graded commutative cup ring
`EvenPadicTateCohomologyRing ℚ 2` is nontrivial and its degree-$0$ splitting class projects
faithfully to level $2$ via `evenPadicTateProjRingHom`. -/
theorem evenPadicTateCohomologyRing_nontrivial :
    Nontrivial (EvenPadicTateCohomologyRing ℚ 2) ∧
      let x : Fin 2 → PadicTateCohomologyClass ℚ 2 1 2 := 0
      (padicTateSplittingChernClass ℚ x 0).proj 2 =
          modMGaloisSplittingChernClass ℚ (fun j ↦ (x j).proj 2) 0 ∧
        padicTateSplittingChernClass ℚ x 3 = 0 := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩, padicTateSplittingChernClass_proj ℚ _ 2 0,
    padicTateSplittingChernClass_eq_zero_of_lt ℚ _ (by decide)⟩
  have h0 : ((1 : EvenPadicTateCohomologyRing ℚ 2) 0).val.proj 1 =
      ((0 : EvenPadicTateCohomologyRing ℚ 2) 0).val.proj 1 := by
    rw [h]
  rw [← DirectSum.of_zero_one, DirectSum.of_eq_same, DirectSum.zero_apply] at h0
  change evenOneVal ℚ (2 ^ 1) = 0 at h0
  have heq : modMTateTwistH0EquivZMod ℚ 2 (evenOneVal ℚ 2) = 1 :=
    (modMTateTwistH0EquivZMod_degreeZeroClass ℚ 2 (ModMTateTwist.tprod ℚ Fin.elim0)
      (fun g ↦ modMTateTwist_zero_smul ℚ 2 g _)).trans
      (modMTateTwistZeroAddEquiv_tprod ℚ 2 Fin.elim0)
  rw [pow_one] at h0
  rw [h0, map_zero] at heq
  exact absurd heq (by decide)

end Witnesses

end NumberTheory.SouleEtaleChernMultiplicativity
