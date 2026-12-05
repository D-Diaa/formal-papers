module

public import PaperLib.NumberTheory.SouleEtaleChernMultiplicativity.TateTwistCohomology
public import PaperLib.NumberTheory.SouleEtaleChernMultiplicativity.WhitneySumMultiplicativity

import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Unit

/-!
# $p$-Adic Inverse-Limit Tate Cohomology and Splitting Chern Classes

This module develops $p$-adic continuous Tate cohomology projective systems, projective-system
Chern-class compatibility over commutative semirings, degree-$0$ cohomology ring projections, and
$p$-adic Kummer / $\mathrm{GL}_N$ first Chern classes under standard Lean axioms, building on
`TateTwistCohomology` and `WhitneySumMultiplicativity`:

1. **$p$-adic inverse-limit Tate cohomology systems**:
   `modMTateTwistPowTransition` ($\mu_{p^s}^{\otimes n} \to_{[G_F]} \mu_{p^r}^{\otimes n}$ for
   $r \le s$), `padicTateCohomologyProj`, `PadicTateCohomologyClass F p n k`, `projHom`, and
   levelwise cup product `padicTateCohomologyCup`.
2. **Projective-system compatibility and degree-$0$ ring structure**:
   `chernClass_projectiveSystem_compat`, `chernClass_zmodPow_compat`,
   `modMTateTwistH0EquivZMod`, `instCommRingPadicTateCohomologyClassDegZero`, the degree-$0$ ring
   projection `PadicTateCohomologyClass.projRingHom`, and `chernClass_padicTate_proj`.
3. **$p$-adic Kummer and $\mathrm{GL}_N$ first Chern classes**:
   `kummerPadicFirstChern`, `glPadicFirstChern`, `glPadicFirstChern_proj_compat`,
   `kummerPadicFirstChern_eq_one_iff`, `kummerPadicFirstChern_proj_surjective`, and
   `padicTateH1_existsUnique_powerClassLimit`.
4. **Non-vacuity witnesses** over $\mathbb{Q}$.
-/

public section

open CategoryTheory AlgebraicTopology
open TauCeti (AbsoluteGaloisGroup)
open scoped TensorProduct Polynomial

universe u

namespace NumberTheory.SouleEtaleChernMultiplicativity

/-! ### 1. $p$-Adic Inverse-Limit Tate Cohomology Systems and Cup Product -/

section PadicTateCohomology

variable (F : Type u) [Field F]

private noncomputable def modMTateTwistPowTransitionTensorAdd {p : ℕ} [NeZero p] (n : ℕ)
    {r s : ℕ} (hrs : r ≤ s) :
    TensorPower (ZMod (p ^ s)) n (TauCeti.KummerCoeff F (p ^ s)) →+
      TensorPower (ZMod (p ^ r)) n (TauCeti.KummerCoeff F (p ^ r)) :=
  let φ := TauCeti.kummerCoeffPow F (pow_dvd_pow p hrs)
  let ringHom : ZMod (p ^ s) →+* ZMod (p ^ r) :=
    ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r))
  PiTensorProduct.liftAddHom
    (fun (pair : ZMod (p ^ s) × (Fin n → TauCeti.KummerCoeff F (p ^ s))) ↦
      ringHom pair.1 • PiTensorProduct.tprod (ZMod (p ^ r)) (fun i ↦ φ (pair.2 i)))
    (fun a f i hi ↦ by
      dsimp only
      have hupd : (fun j ↦ φ (f j)) = Function.update (fun j ↦ φ (f j)) i 0 := by
        ext j; by_cases hji : j = i <;> simp [hji, hi]
      rw [hupd, MultilinearMap.map_update_zero, smul_zero])
    (fun f ↦ by simp)
    (fun a f i x y ↦ by
      dsimp only
      simp only [← smul_add]; congr 1
      have hx : (fun j ↦ φ (Function.update f i x j)) =
          Function.update (fun j ↦ φ (f j)) i (φ x) := by
        ext j; by_cases hji : j = i <;> simp [hji]
      have hy : (fun j ↦ φ (Function.update f i y j)) =
          Function.update (fun j ↦ φ (f j)) i (φ y) := by
        ext j; by_cases hji : j = i <;> simp [hji]
      have hxy : (fun j ↦ φ (Function.update f i (x + y) j)) =
          Function.update (fun j ↦ φ (f j)) i (φ x + φ y) := by
        ext j; by_cases hji : j = i <;> simp [hji, map_add]
      rw [hx, hy, hxy, MultilinearMap.map_update_add])
    (fun a b f ↦ by simp [add_smul])
    (fun a f i c ↦ by
      dsimp only
      have hsmul : c • f i = (c.val : ℕ) • f i := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ s)) c.val (f i), ZMod.natCast_zmod_val]
      have hupd : (fun j ↦ φ (Function.update f i (c • f i) j)) =
          Function.update (fun j ↦ φ (f j)) i ((c.val : ZMod (p ^ r)) • φ (f i)) := by
        ext j; by_cases hji : j = i
        · subst hji; simp only [Function.update_self]
          rw [hsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ r))]
        · simp [hji]
      rw [hupd, MultilinearMap.map_update_smul, smul_smul, Function.update_eq_self]
      have hring : ringHom (c * a) = (c.val : ZMod (p ^ r)) * ringHom a := by
        rw [map_mul]; congr 1
        conv_lhs => rw [← ZMod.natCast_zmod_val c]
        exact map_natCast ringHom c.val
      rw [hring, RingHom.id_apply, mul_comm (ringHom a) (c.val : ZMod (p ^ r))])

private noncomputable def modMTateTwistPowTransitionAdd {p : ℕ} [NeZero p] (n : ℕ) {r s : ℕ}
    (hrs : r ≤ s) :
    ModMTateTwist F (p ^ s) n →+ ModMTateTwist F (p ^ r) n :=
  (ModMTateTwist.toTensorLinearEquiv F (p ^ r) n).symm.toAddMonoidHom.comp
    ((modMTateTwistPowTransitionTensorAdd F n hrs).comp
      (ModMTateTwist.toTensorLinearEquiv F (p ^ s) n).toAddMonoidHom)

private theorem modMTateTwistPowTransitionAdd_tprod {p : ℕ} [NeZero p] (n : ℕ) {r s : ℕ}
    (hrs : r ≤ s) (u : ZMod (p ^ s)) (h : Fin n → TauCeti.KummerCoeff F (p ^ s)) :
    modMTateTwistPowTransitionAdd F n hrs (u • ModMTateTwist.tprod F h) =
      ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r)) u •
        ModMTateTwist.tprod F
          (fun i ↦ TauCeti.kummerCoeffPow F (pow_dvd_pow p hrs) (h i)) := by
  ext
  change modMTateTwistPowTransitionTensorAdd F n hrs
      (u • PiTensorProduct.tprod (ZMod (p ^ s)) h) =
    ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r)) u •
      PiTensorProduct.tprod (ZMod (p ^ r))
        (fun i ↦ TauCeti.kummerCoeffPow F (pow_dvd_pow p hrs) (h i))
  have ht : u • PiTensorProduct.tprod (ZMod (p ^ s)) h =
      PiTensorProduct.tprodCoeff (ZMod (p ^ s)) u h := by
    change u • PiTensorProduct.tprodCoeff (ZMod (p ^ s)) 1 h = _
    rw [PiTensorProduct.smul_tprodCoeff', smul_eq_mul, mul_one]
  rw [ht]; rfl

private theorem modMTateTwistPowTransitionAdd_smul {p : ℕ} [NeZero p] (n : ℕ) {r s : ℕ}
    (hrs : r ≤ s) (g : AbsoluteGaloisGroup F) (x : ModMTateTwist F (p ^ s) n) :
    modMTateTwistPowTransitionAdd F n hrs (g • x) =
      g • modMTateTwistPowTransitionAdd F n hrs x := by
  induction x using ModMTateTwist.induction_on with
  | smul_tprod a f =>
    rw [smul_comm g a, modMTateTwist_smul_tprod, modMTateTwistPowTransitionAdd_tprod,
      modMTateTwistPowTransitionAdd_tprod, smul_comm g, modMTateTwist_smul_tprod]
    congr 3; funext i; exact (TauCeti.kummerCoeffPow F (pow_dvd_pow p hrs)).map_smul g (f i)
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

/-- Transition homomorphism $\mu_{p^s}^{\otimes n} \to_{[G_F]} \mu_{p^r}^{\otimes n}$ for
$r \le s$, induced componentwise on tensor powers by `TauCeti.kummerCoeffPow`. -/
noncomputable def modMTateTwistPowTransition {p : ℕ} [NeZero p] (n : ℕ) {r s : ℕ} (hrs : r ≤ s) :
    modMTateTwistRep F (p ^ s) n ⟶ modMTateTwistRep F (p ^ r) n :=
  TauCeti.ofDiscreteModuleMap (modMTateTwistPowTransitionAdd F n hrs).toIntLinearMap
    (modMTateTwistPowTransitionAdd_smul F n hrs)

@[simp, grind =] theorem modMTateTwistPowTransition_hom_smul_tprod {p : ℕ} [NeZero p] (n : ℕ)
    {r s : ℕ} (hrs : r ≤ s) (u : ZMod (p ^ s)) (h : Fin n → TauCeti.KummerCoeff F (p ^ s)) :
    (modMTateTwistPowTransition F (p := p) n hrs).hom (u • ModMTateTwist.tprod F h) =
      ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r)) u •
        ModMTateTwist.tprod F (fun i ↦ TauCeti.kummerCoeffPow F (pow_dvd_pow p hrs) (h i)) :=
  (TauCeti.ofDiscreteModuleMap_hom_apply _ _ _).trans
    (modMTateTwistPowTransitionAdd_tprod F n hrs u h)

private theorem modMTateTwistPowTransition_hom_apply {p : ℕ} [NeZero p] (n : ℕ) {r s : ℕ}
    (hrs : r ≤ s) (x : ModMTateTwist F (p ^ s) n) :
    (modMTateTwistPowTransition F (p := p) n hrs).hom x =
      modMTateTwistPowTransitionAdd F n hrs x :=
  TauCeti.ofDiscreteModuleMap_hom_apply _ _ x

/-- Induced cohomology transition map
$H_{\mathrm{cont}}^k(G_F, \mu_{p^s}^{\otimes n}) \to
H_{\mathrm{cont}}^k(G_F, \mu_{p^r}^{\otimes n})$ for $r \le s$. -/
@[expose] noncomputable def padicTateCohomologyProj {p : ℕ} [NeZero p] (n k : ℕ) {r s : ℕ}
    (hrs : r ≤ s) :
    continuousCohomology k (modMTateTwistRep F (p ^ s) n) →+
      continuousCohomology k (modMTateTwistRep F (p ^ r) n) :=
  (TauCeti.ContinuousCohomology.coeffMap
    (modMTateTwistPowTransition F n hrs) k).hom.toLinearMap.toAddMonoidHom

theorem padicTateCohomologyProj_def {p : ℕ} [NeZero p] (n k : ℕ) {r s : ℕ} (hrs : r ≤ s)
    (c : continuousCohomology k (modMTateTwistRep F (p ^ s) n)) :
    padicTateCohomologyProj F n k hrs c =
      TauCeti.ContinuousCohomology.coeffMap
        (modMTateTwistPowTransition F n hrs) k c := rfl

private theorem modMTateTwistPowTransitionAdd_refl {p : ℕ} [NeZero p] (n r : ℕ)
    (x : ModMTateTwist F (p ^ r) n) :
    modMTateTwistPowTransitionAdd F n (le_refl r) x = x := by
  induction x using ModMTateTwist.induction_on with
  | smul_tprod a f =>
    rw [modMTateTwistPowTransitionAdd_tprod, ZMod.castHom_self, RingHom.id_apply]
    congr 3; funext i
    apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
    rw [TauCeti.coe_toMul_kummerCoeffPow, Nat.div_self (pow_pos (NeZero.pos p) r), pow_one]
  | add x y hx hy => rw [map_add, hx, hy]

theorem modMTateTwistPowTransition_refl {p : ℕ} [NeZero p] (n r : ℕ) :
    modMTateTwistPowTransition F (p := p) n (le_refl r) =
      𝟙 (modMTateTwistRep F (p ^ r) n) := by
  apply TopRep.hom_ext; ext (x : ModMTateTwist F (p ^ r) n)
  exact (modMTateTwistPowTransition_hom_apply F n (le_refl r) x).trans
    (modMTateTwistPowTransitionAdd_refl F n r x)

private theorem modMTateTwistPowTransitionAdd_comp {p : ℕ} [NeZero p] (n : ℕ) {r s t : ℕ}
    (hrs : r ≤ s) (hst : s ≤ t) (x : ModMTateTwist F (p ^ t) n) :
    modMTateTwistPowTransitionAdd F n hrs (modMTateTwistPowTransitionAdd F n hst x) =
      modMTateTwistPowTransitionAdd F n (hrs.trans hst) x := by
  induction x using ModMTateTwist.induction_on with
  | smul_tprod a f =>
    rw [modMTateTwistPowTransitionAdd_tprod, modMTateTwistPowTransitionAdd_tprod,
      modMTateTwistPowTransitionAdd_tprod,
      ← RingHom.comp_apply (ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r)))
        (ZMod.castHom (pow_dvd_pow p hst) (ZMod (p ^ s)))]
    have hring : (ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r))).comp
        (ZMod.castHom (pow_dvd_pow p hst) (ZMod (p ^ s))) =
        ZMod.castHom (pow_dvd_pow p (hrs.trans hst)) (ZMod (p ^ r)) := by ext1; simp
    rw [hring]; congr 3; funext i
    apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
    rw [TauCeti.coe_toMul_kummerCoeffPow, TauCeti.coe_toMul_kummerCoeffPow,
      TauCeti.coe_toMul_kummerCoeffPow, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul]
    congr 1
    calc (p ^ t / p ^ s) * (p ^ s / p ^ r)
        = p ^ (t - s) * p ^ (s - r) := by
          rw [← Nat.pow_div hst (NeZero.pos p), ← Nat.pow_div hrs (NeZero.pos p)]
      _ = p ^ (t - r) := by rw [← pow_add]; congr 1; omega
      _ = p ^ t / p ^ r := (Nat.pow_div (hrs.trans hst) (NeZero.pos p)).symm
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem modMTateTwistPowTransition_comp {p : ℕ} [NeZero p] (n : ℕ) {r s t : ℕ}
    (hrs : r ≤ s) (hst : s ≤ t) :
    modMTateTwistPowTransition F (p := p) n hst ≫
        modMTateTwistPowTransition F (p := p) n hrs =
      modMTateTwistPowTransition F (p := p) n (hrs.trans hst) := by
  apply TopRep.hom_ext; ext (x : ModMTateTwist F (p ^ t) n)
  exact (congrArg (modMTateTwistPowTransition F (p := p) n hrs).hom
    (modMTateTwistPowTransition_hom_apply F n hst x)).trans
    ((modMTateTwistPowTransition_hom_apply F n hrs _).trans
      ((modMTateTwistPowTransitionAdd_comp F n hrs hst x).trans
        (modMTateTwistPowTransition_hom_apply F n (hrs.trans hst) x).symm))

@[simp] theorem padicTateCohomologyProj_refl {p : ℕ} [NeZero p] (n k r : ℕ)
    (c : continuousCohomology k (modMTateTwistRep F (p ^ r) n)) :
    padicTateCohomologyProj F n k (le_refl r) c = c := by
  rw [padicTateCohomologyProj_def, modMTateTwistPowTransition_refl,
    TauCeti.ContinuousCohomology.coeffMap_id]
  rfl

theorem padicTateCohomologyProj_comp {p : ℕ} [NeZero p] (n k : ℕ) {r s t : ℕ}
    (hrs : r ≤ s) (hst : s ≤ t)
    (c : continuousCohomology k (modMTateTwistRep F (p ^ t) n)) :
    padicTateCohomologyProj F n k hrs (padicTateCohomologyProj F n k hst c) =
      padicTateCohomologyProj F n k (hrs.trans hst) c := by
  rw [padicTateCohomologyProj_def, padicTateCohomologyProj_def, padicTateCohomologyProj_def]
  change (TauCeti.ContinuousCohomology.coeffMap (modMTateTwistPowTransition F n hst) k ≫
    TauCeti.ContinuousCohomology.coeffMap (modMTateTwistPowTransition F n hrs) k) c = _
  rw [← TauCeti.ContinuousCohomology.coeffMap_comp, modMTateTwistPowTransition_comp]

/-- Compatibility of `modMTateTwistPowTransition` with the tensor-multiplication pairing
`modMTateTwistMulPairing`. -/
theorem modMTateTwistPowTransition_mulPairing {p : ℕ} [NeZero p] (a b : ℕ)
    {r s : ℕ} (hrs : r ≤ s) (x : ModMTateTwist F (p ^ s) a)
    (y : ModMTateTwist F (p ^ s) b) :
    (modMTateTwistPowTransition F (p := p) (a + b) hrs).hom
        ((modMTateTwistMulPairing F (p ^ s) a b).bil x y) =
      (modMTateTwistMulPairing F (p ^ r) a b).bil
        ((modMTateTwistPowTransition F (p := p) a hrs).hom x)
        ((modMTateTwistPowTransition F (p := p) b hrs).hom y) := by
  induction x using ModMTateTwist.induction_on with
  | smul_tprod u p₀ =>
    induction y using ModMTateTwist.induction_on with
    | smul_tprod v q₀ =>
      rw [modMTateTwistMulPairing_bil_smul_tprod, modMTateTwistPowTransition_hom_smul_tprod,
        modMTateTwistPowTransition_hom_smul_tprod, modMTateTwistPowTransition_hom_smul_tprod,
        modMTateTwistMulPairing_bil_smul_tprod, map_mul]
      congr 2; funext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [← modMTateTwistMulBiadd_apply, modMTateTwistPowTransition_hom_apply, map_add]
        at hy₁ hy₂ ⊢
      rw [hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [← modMTateTwistMulBiadd_apply, modMTateTwistPowTransition_hom_apply, map_add,
      AddMonoidHom.add_apply] at hx₁ hx₂ ⊢
    rw [hx₁, hx₂]

/-- Compatibility of `padicTateCohomologyProj` with the cup product along
`modMTateTwistMulPairing`. -/
theorem padicTateCohomologyProj_mulPairing {p : ℕ} [NeZero p] (a b k₁ k₂ : ℕ)
    {r s : ℕ} (hrs : r ≤ s)
    (c₁ : continuousCohomology k₁ (modMTateTwistRep F (p ^ s) a))
    (c₂ : continuousCohomology k₂ (modMTateTwistRep F (p ^ s) b)) :
    padicTateCohomologyProj F (a + b) (k₁ + k₂) hrs
        ((modMTateTwistMulPairing F (p ^ s) a b).cup k₁ k₂ c₁ c₂) =
      (modMTateTwistMulPairing F (p ^ r) a b).cup k₁ k₂
        (padicTateCohomologyProj F a k₁ hrs c₁)
        (padicTateCohomologyProj F b k₂ hrs c₂) := by
  rw [padicTateCohomologyProj_def, padicTateCohomologyProj_def, padicTateCohomologyProj_def]
  exact (modMTateTwistMulPairing F (p ^ s) a b).cup_coeffMap
    (modMTateTwistMulPairing F (p ^ r) a b)
    (modMTateTwistPowTransition F a hrs) (modMTateTwistPowTransition F b hrs)
    (modMTateTwistPowTransition F (a + b) hrs)
    (fun x y ↦ modMTateTwistPowTransition_mulPairing F a b hrs x y) k₁ k₂ c₁ c₂

/-- A **$p$-adic continuous Tate cohomology class** in degree $k$ with twist $n$: a compatible
inverse-limit family $(x_r)_{r \in \mathbb{N}}$ with $x_r \in H_{\mathrm{cont}}^k(G_F,
\mu_{p^r}^{\otimes n})$ satisfying $\pi_{r,s}(x_s) = x_r$ for all $r \le s$. -/
structure PadicTateCohomologyClass (p : ℕ) [NeZero p] (n k : ℕ) where
  /-- Level-$r$ component in $H_{\mathrm{cont}}^k(G_F, \mu_{p^r}^{\otimes n})$. -/
  proj : ∀ r : ℕ, continuousCohomology k (modMTateTwistRep F (p ^ r) n)
  /-- Inverse-limit transition compatibility across levels $r \le s$. -/
  compat : ∀ ⦃r s : ℕ⦄ (hrs : r ≤ s),
    padicTateCohomologyProj F n k hrs (proj s) = proj r

namespace PadicTateCohomologyClass

variable {F}

@[ext] theorem ext {p : ℕ} [NeZero p] {n k : ℕ} {x y : PadicTateCohomologyClass F p n k}
    (h : ∀ r : ℕ, x.proj r = y.proj r) : x = y := by
  cases x; cases y; congr; exact funext h

noncomputable instance instZero (p : ℕ) [NeZero p] (n k : ℕ) :
    Zero (PadicTateCohomologyClass F p n k) :=
  ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ map_zero _⟩⟩

noncomputable instance instAdd (p : ℕ) [NeZero p] (n k : ℕ) :
    Add (PadicTateCohomologyClass F p n k) :=
  ⟨fun x y ↦ ⟨fun r ↦ x.proj r + y.proj r,
    fun _ _ hrs ↦ by rw [map_add, x.compat hrs, y.compat hrs]⟩⟩

noncomputable instance instNeg (p : ℕ) [NeZero p] (n k : ℕ) :
    Neg (PadicTateCohomologyClass F p n k) :=
  ⟨fun x ↦ ⟨fun r ↦ -x.proj r, fun _ _ hrs ↦ by rw [map_neg, x.compat hrs]⟩⟩

noncomputable instance instSub (p : ℕ) [NeZero p] (n k : ℕ) :
    Sub (PadicTateCohomologyClass F p n k) :=
  ⟨fun x y ↦ ⟨fun r ↦ x.proj r - y.proj r,
    fun _ _ hrs ↦ by rw [map_sub, x.compat hrs, y.compat hrs]⟩⟩

noncomputable instance instSMulNat (p : ℕ) [NeZero p] (n k : ℕ) :
    SMul ℕ (PadicTateCohomologyClass F p n k) :=
  ⟨fun c x ↦ ⟨fun r ↦ c • x.proj r, fun _ _ hrs ↦ by rw [map_nsmul, x.compat hrs]⟩⟩

noncomputable instance instSMulInt (p : ℕ) [NeZero p] (n k : ℕ) :
    SMul ℤ (PadicTateCohomologyClass F p n k) :=
  ⟨fun c x ↦ ⟨fun r ↦ c • x.proj r, fun _ _ hrs ↦ by rw [map_zsmul, x.compat hrs]⟩⟩

noncomputable instance instAddCommGroup (p : ℕ) [NeZero p] (n k : ℕ) :
    AddCommGroup (PadicTateCohomologyClass F p n k) where
  add_assoc _ _ _ := by ext r; exact add_assoc _ _ _
  zero_add _ := by ext r; exact zero_add _
  add_zero _ := by ext r; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by ext r; exact zero_nsmul _
  nsmul_succ c x := by ext r; exact succ_nsmul (x.proj r) c
  zsmul := (· • ·)
  zsmul_zero' _ := by ext r; exact zero_zsmul _
  zsmul_succ' c x := by
    ext r; change ((c : ℤ) + 1) • x.proj r = (c : ℤ) • x.proj r + x.proj r
    exact (add_zsmul (x.proj r) (c : ℤ) 1).trans (by rw [one_zsmul])
  zsmul_neg' c x := by
    ext r; change (Int.negSucc c) • x.proj r = -(((c + 1 : ℕ) : ℤ) • x.proj r)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one]
  neg_add_cancel _ := by ext r; exact neg_add_cancel _
  add_comm _ _ := by ext r; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext r; exact sub_eq_add_neg _ _

/-- Level-$r$ projection homomorphism from `PadicTateCohomologyClass F p n k`. -/
@[expose] noncomputable def projHom (p : ℕ) [NeZero p] (n k r : ℕ) :
    PadicTateCohomologyClass F p n k →+ continuousCohomology k (modMTateTwistRep F (p ^ r) n) where
  toFun x := x.proj r
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem projHom_apply (p : ℕ) [NeZero p] (n k r : ℕ)
    (x : PadicTateCohomologyClass F p n k) : projHom p n k r x = x.proj r := rfl

@[simp, grind =] theorem proj_zero (p : ℕ) [NeZero p] (n k r : ℕ) :
    (0 : PadicTateCohomologyClass F p n k).proj r = 0 := rfl

@[simp, grind =] theorem proj_add (p : ℕ) [NeZero p] (n k r : ℕ)
    (x y : PadicTateCohomologyClass F p n k) : (x + y).proj r = x.proj r + y.proj r := rfl

@[simp, grind =] theorem proj_neg (p : ℕ) [NeZero p] (n k r : ℕ)
    (x : PadicTateCohomologyClass F p n k) : (-x).proj r = -x.proj r := rfl

@[simp, grind =] theorem proj_sub (p : ℕ) [NeZero p] (n k r : ℕ)
    (x y : PadicTateCohomologyClass F p n k) : (x - y).proj r = x.proj r - y.proj r := rfl

@[simp, grind =] theorem proj_nsmul (p : ℕ) [NeZero p] (n k r c : ℕ)
    (x : PadicTateCohomologyClass F p n k) : (c • x).proj r = c • x.proj r := rfl

@[simp, grind =] theorem proj_zsmul (p : ℕ) [NeZero p] (n k r : ℕ) (c : ℤ)
    (x : PadicTateCohomologyClass F p n k) : (c • x).proj r = c • x.proj r := rfl

end PadicTateCohomologyClass

/-- Levelwise cup product on `PadicTateCohomologyClass`, sending
`PadicTateCohomologyClass F p a k₁` and `PadicTateCohomologyClass F p b k₂` to
`PadicTateCohomologyClass F p (a + b) (k₁ + k₂)`. -/
@[expose] noncomputable def padicTateCohomologyCup {p : ℕ} [NeZero p] (a b k₁ k₂ : ℕ) :
    PadicTateCohomologyClass F p a k₁ →+
      PadicTateCohomologyClass F p b k₂ →+
        PadicTateCohomologyClass F p (a + b) (k₁ + k₂) :=
  AddMonoidHom.mk'
    (fun x ↦
      { toFun y :=
          { proj r := (modMTateTwistMulPairing F (p ^ r) a b).cup k₁ k₂ (x.proj r) (y.proj r)
            compat r s hrs := by
              rw [padicTateCohomologyProj_mulPairing, x.compat hrs, y.compat hrs] }
        map_zero' := by ext r; simp
        map_add' y₁ y₂ := by ext r; simp })
    (fun x₁ x₂ ↦ AddMonoidHom.ext fun y ↦ by
      ext r
      change (modMTateTwistMulPairing F (p ^ r) a b).cup k₁ k₂ (x₁.proj r + x₂.proj r) (y.proj r) =
        (modMTateTwistMulPairing F (p ^ r) a b).cup k₁ k₂ (x₁.proj r) (y.proj r) +
          (modMTateTwistMulPairing F (p ^ r) a b).cup k₁ k₂ (x₂.proj r) (y.proj r)
      exact congrArg (fun f ↦ f (y.proj r))
        (((modMTateTwistMulPairing F (p ^ r) a b).cup k₁ k₂).map_add' (x₁.proj r) (x₂.proj r)))

/-- Level-$r$ projection of `padicTateCohomologyCup` is the level-$r$ cup product. -/
@[simp, grind =] theorem padicTateCohomologyCup_proj {p : ℕ} [NeZero p] (a b k₁ k₂ r : ℕ)
    (x : PadicTateCohomologyClass F p a k₁) (y : PadicTateCohomologyClass F p b k₂) :
    (padicTateCohomologyCup F a b k₁ k₂ x y).proj r =
      (modMTateTwistMulPairing F (p ^ r) a b).cup k₁ k₂ (x.proj r) (y.proj r) := rfl

end PadicTateCohomology

/-! ### 2. Projective-System Compatibility and Degree-$0$ Ring Structure -/

section ProjectiveSystemAndDegreeZero

/-- **Projective-system transition compatibility**: for any projective system of commutative
semirings $(R_r, \pi_{r,s})$ and any compatible family of splitting tuples $x_r : \iota \to R_r$,
the Chern classes satisfy $\pi_{r,s}(c_i(x_s)) = c_i(x_r)$. -/
theorem chernClass_projectiveSystem_compat {R : ℕ → Type*} [∀ r, CommSemiring (R r)]
    (π : ∀ ⦃r s : ℕ⦄, r ≤ s → R s →+* R r) {ι : Type*} [Fintype ι] (x : ι → ∀ r, R r)
    (hx : ∀ j ⦃r s : ℕ⦄ (hrs : r ≤ s), π hrs (x j s) = x j r)
    {r s : ℕ} (hrs : r ≤ s) (i : ℕ) :
    π hrs (chernClass (fun j ↦ x j s) i) = chernClass (fun j ↦ x j r) i := by
  rw [map_chernClass]; congr 1; funext j; exact hx j hrs

/-- Specialization of `chernClass_projectiveSystem_compat` to the $\mathbb{Z}/p^r\mathbb{Z}$
projective system. -/
theorem chernClass_zmodPow_compat {p : ℕ} {ι : Type*} [Fintype ι] (x : ι → ∀ r, ZMod (p ^ r))
    (hx : ∀ j ⦃r s : ℕ⦄ (hrs : r ≤ s),
      ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r)) (x j s) = x j r)
    {r s : ℕ} (hrs : r ≤ s) (i : ℕ) :
    ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r)) (chernClass (fun j ↦ x j s) i) =
      chernClass (fun j ↦ x j r) i :=
  chernClass_projectiveSystem_compat
    (fun _ _ hrs ↦ ZMod.castHom (pow_dvd_pow p hrs) (ZMod _)) x hx hrs i

variable (F : Type u) [Field F]

private theorem modMTateTwistRep_zero_smul (m : ℕ) (g : AbsoluteGaloisGroup F)
    (u : (modMTateTwistRep F m 0).V) : (modMTateTwistRep F m 0).ρ g u = u :=
  modMTateTwist_zero_smul F m g u

private noncomputable def modMTateTwistRepZeroEquiv (m : ℕ) :
    (modMTateTwistRep F m 0).V ≃+ ZMod m :=
  ({ toFun := id, invFun := id, left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl } :
    (modMTateTwistRep F m 0).V ≃+ ModMTateTwist F m 0).trans (modMTateTwistZeroAddEquiv F m)

private noncomputable def modMTateTwistRepToMod (m : ℕ) :
    (modMTateTwistRep F m 0).V ≃+ ModMTateTwist F m 0 where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Canonical additive equivalence $H_{\mathrm{cont}}^0(G_F, \mu_m^{\otimes 0}) \simeq_+
\mathbb{Z}/m\mathbb{Z}$ induced by `zeroIso` and `modMTateTwistZeroAddEquiv`. -/
noncomputable def modMTateTwistH0EquivZMod (m : ℕ) :
    continuousCohomology 0 (modMTateTwistRep F m 0) ≃+ ZMod m where
  toFun c := modMTateTwistRepZeroEquiv F m
    ((_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom c).val
  invFun r := TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0)
    ((modMTateTwistRepZeroEquiv F m).symm r) (fun g ↦ modMTateTwistRep_zero_smul F m g _)
  left_inv c := by
    have hinj : Function.Injective
        (_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom :=
      (ConcreteCategory.bijective_of_isIso
        (_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom).1
    apply hinj; apply Subtype.ext
    change ((_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom
        (TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0)
          ((modMTateTwistRepZeroEquiv F m).symm (modMTateTwistRepZeroEquiv F m
            ((_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom c).val))
          (fun g ↦ modMTateTwistRep_zero_smul F m g _))).val =
      ((_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom c).val
    rw [TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass, AddEquiv.symm_apply_apply]
  right_inv r := by
    change modMTateTwistRepZeroEquiv F m
      ((_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom
        (TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0)
          ((modMTateTwistRepZeroEquiv F m).symm r)
          (fun g ↦ modMTateTwistRep_zero_smul F m g _))).val = r
    rw [TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass, AddEquiv.apply_symm_apply]
  map_add' c₁ c₂ := by
    have hadd :
        ((_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom (c₁ + c₂)).val =
          ((_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom c₁).val +
            ((_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom c₂).val :=
      congrArg Subtype.val
        ((_root_.ContinuousCohomology.zeroIso
          (modMTateTwistRep F m 0)).hom.hom.toLinearMap.map_add c₁ c₂)
    rw [hadd, map_add]

@[simp, grind =] theorem modMTateTwistH0EquivZMod_degreeZeroClass (m : ℕ)
    (u : ModMTateTwist F m 0)
    (hu : ∀ g : AbsoluteGaloisGroup F, (modMTateTwistRep F m 0).ρ g u = u) :
    modMTateTwistH0EquivZMod F m
        (TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0) u hu) =
      modMTateTwistZeroAddEquiv F m u := by
  let u' : (modMTateTwistRep F m 0).V := (modMTateTwistRepToMod F m).symm u
  have hu' : ∀ g : AbsoluteGaloisGroup F, (modMTateTwistRep F m 0).ρ g u' = u' := hu
  have h : ((_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F m 0)).hom
      (TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0) u' hu')).val = u' :=
    TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass u' hu'
  exact congrArg (modMTateTwistRepZeroEquiv F m) h

private theorem modMTateTwistH0EquivZMod_symm_zsmul_one (m : ℕ) (k : ℤ) :
    (modMTateTwistH0EquivZMod F m).symm (k : ZMod m) =
      k • (modMTateTwistH0EquivZMod F m).symm 1 := by
  apply (modMTateTwistH0EquivZMod F m).injective
  rw [AddEquiv.apply_symm_apply, map_zsmul, AddEquiv.apply_symm_apply, zsmul_one]

/-- `modMTateTwistH0EquivZMod` intertwines the degree-$(0,0)$ cup product with multiplication
in $\mathbb{Z}/m\mathbb{Z}$. -/
@[simp, grind =] theorem modMTateTwistH0EquivZMod_cup (m : ℕ)
    (c₁ c₂ : continuousCohomology 0 (modMTateTwistRep F m 0)) :
    modMTateTwistH0EquivZMod F m ((modMTateTwistMulPairing F m 0 0).cup 0 0 c₁ c₂) =
      modMTateTwistH0EquivZMod F m c₁ * modMTateTwistH0EquivZMod F m c₂ := by
  obtain ⟨k₁, hk₁⟩ := ZMod.intCast_surjective (modMTateTwistH0EquivZMod F m c₁)
  obtain ⟨k₂, hk₂⟩ := ZMod.intCast_surjective (modMTateTwistH0EquivZMod F m c₂)
  have hc₁ : c₁ = k₁ • (modMTateTwistH0EquivZMod F m).symm 1 := by
    rw [← modMTateTwistH0EquivZMod_symm_zsmul_one, hk₁, AddEquiv.symm_apply_apply]
  have hc₂ : c₂ = k₂ • (modMTateTwistH0EquivZMod F m).symm 1 := by
    rw [← modMTateTwistH0EquivZMod_symm_zsmul_one, hk₂, AddEquiv.symm_apply_apply]
  let u₀ : (modMTateTwistRep F m 0).V := (modMTateTwistRepZeroEquiv F m).symm 1
  have hu₀ : ∀ g : AbsoluteGaloisGroup F, (modMTateTwistRep F m 0).ρ g u₀ = u₀ :=
    fun g ↦ modMTateTwistRep_zero_smul F m g _
  have hone : (modMTateTwistH0EquivZMod F m).symm 1 =
      TauCeti.ContinuousCohomology.degreeZeroClass (modMTateTwistRep F m 0) u₀ hu₀ := rfl
  have hright : ∀ v : (modMTateTwistRep F m 0).V,
      (modMTateTwistMulPairing F m 0 0).bil v u₀ = v := fun v ↦ by
    let v' : ModMTateTwist F m 0 := modMTateTwistRepToMod F m v
    let u₀' : ModMTateTwist F m 0 := modMTateTwistRepToMod F m u₀
    apply ModMTateTwist.ext
    change ((modMTateTwistMulPairing F m 0 0).bil v' u₀').toTensor = v'.toTensor
    rw [modMTateTwistMulPairing_bil_toTensor]
    have hu₀_eq : u₀' = ModMTateTwist.tprod F Fin.elim0 := by
      change (modMTateTwistZeroAddEquiv F m).symm 1 = _
      rw [modMTateTwistZeroAddEquiv_symm_apply, one_smul]
    rw [hu₀_eq, ModMTateTwist.toTensor_tprod]
    have hm1 := TensorPower.mul_one v'.toTensor
    rw [TensorPower.cast_refl, LinearEquiv.refl_apply] at hm1; exact hm1
  have hcup11 : (modMTateTwistMulPairing F m 0 0).cup 0 0
      ((modMTateTwistH0EquivZMod F m).symm 1) ((modMTateTwistH0EquivZMod F m).symm 1) =
      (modMTateTwistH0EquivZMod F m).symm 1 := by
    rw [hone]; exact (modMTateTwistMulPairing F m 0 0).cup_one_right u₀ hright hu₀ 0 _
  have hcup : (modMTateTwistMulPairing F m 0 0).cup 0 0 c₁ c₂ =
      (k₁ * k₂) • (modMTateTwistH0EquivZMod F m).symm 1 := by
    conv_lhs => rw [hc₁, hc₂]
    have hadd1 := map_zsmul ((modMTateTwistMulPairing F m 0 0).cup 0 0)
      k₁ ((modMTateTwistH0EquivZMod F m).symm 1)
    rw [congrArg (fun f ↦ f (k₂ • (modMTateTwistH0EquivZMod F m).symm 1)) hadd1]
    change k₁ • (((modMTateTwistMulPairing F m 0 0).cup 0 0)
        ((modMTateTwistH0EquivZMod F m).symm 1) (k₂ • (modMTateTwistH0EquivZMod F m).symm 1)) =
      (k₁ * k₂) • (modMTateTwistH0EquivZMod F m).symm 1
    rw [map_zsmul, hcup11, smul_smul]
  rw [hcup, map_zsmul, AddEquiv.apply_symm_apply, zsmul_one, ← hk₁, ← hk₂, Int.cast_mul]

private theorem modMTateTwistH0EquivZMod_proj {p : ℕ} [NeZero p] {r s : ℕ} (hrs : r ≤ s)
    (c : continuousCohomology 0 (modMTateTwistRep F (p ^ s) 0)) :
    modMTateTwistH0EquivZMod F (p ^ r) (padicTateCohomologyProj F 0 0 hrs c) =
      ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r)) (modMTateTwistH0EquivZMod F (p ^ s) c) := by
  have hcomm := congrArg (fun f : continuousCohomology 0 (modMTateTwistRep F (p ^ s) 0) ⟶
      TopRep.invariants (modMTateTwistRep F (p ^ r) 0) ↦ (f c).val)
    (TauCeti.ContinuousCohomology.coeffMap_comp_zeroIso_hom
      (modMTateTwistPowTransition F (p := p) 0 hrs))
  simp only [ConcreteCategory.comp_apply] at hcomm
  change modMTateTwistRepZeroEquiv F (p ^ r)
      ((_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F (p ^ r) 0)).hom
        (padicTateCohomologyProj F 0 0 hrs c)).val = _
  rw [padicTateCohomologyProj_def, hcomm]
  let c₀ : ModMTateTwist F (p ^ s) 0 := modMTateTwistRepToMod F (p ^ s)
    ((_root_.ContinuousCohomology.zeroIso (modMTateTwistRep F (p ^ s) 0)).hom c).val
  have hz : c₀ = (modMTateTwistH0EquivZMod F (p ^ s) c) • ModMTateTwist.tprod F Fin.elim0 :=
    ((modMTateTwistZeroAddEquiv F (p ^ s)).symm_apply_apply c₀).symm.trans
      (modMTateTwistZeroAddEquiv_symm_apply F (p ^ s) _)
  change modMTateTwistZeroAddEquiv F (p ^ r)
      ((modMTateTwistPowTransition F (p := p) 0 hrs).hom c₀) = _
  rw [hz, modMTateTwistPowTransition_hom_smul_tprod, modMTateTwistZeroAddEquiv_smul,
    modMTateTwistZeroAddEquiv_tprod, mul_one]

variable {F}

/-- Commutative ring structure on `PadicTateCohomologyClass F p 0 0` given by
`padicTateCohomologyCup F 0 0 0 0`. -/
noncomputable instance instCommRingPadicTateCohomologyClassDegZero (p : ℕ) [NeZero p] :
    CommRing (PadicTateCohomologyClass F p 0 0) where
  mul x y := padicTateCohomologyCup F 0 0 0 0 x y
  one :=
    { proj r := (modMTateTwistH0EquivZMod F (p ^ r)).symm 1
      compat r s hrs := by
        apply (modMTateTwistH0EquivZMod F (p ^ r)).injective
        rw [modMTateTwistH0EquivZMod_proj, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
          map_one] }
  mul_assoc x y z := by
    ext r; apply (modMTateTwistH0EquivZMod F (p ^ r)).injective
    change modMTateTwistH0EquivZMod F (p ^ r) ((modMTateTwistMulPairing F (p ^ r) 0 0).cup 0 0
      ((modMTateTwistMulPairing F (p ^ r) 0 0).cup 0 0 (x.proj r) (y.proj r)) (z.proj r)) =
      modMTateTwistH0EquivZMod F (p ^ r) ((modMTateTwistMulPairing F (p ^ r) 0 0).cup 0 0
        (x.proj r) ((modMTateTwistMulPairing F (p ^ r) 0 0).cup 0 0 (y.proj r) (z.proj r)))
    rw [modMTateTwistH0EquivZMod_cup, modMTateTwistH0EquivZMod_cup,
      modMTateTwistH0EquivZMod_cup, modMTateTwistH0EquivZMod_cup, mul_assoc]
  one_mul x := by
    ext r; apply (modMTateTwistH0EquivZMod F (p ^ r)).injective
    change modMTateTwistH0EquivZMod F (p ^ r) ((modMTateTwistMulPairing F (p ^ r) 0 0).cup 0 0
      ((modMTateTwistH0EquivZMod F (p ^ r)).symm 1) (x.proj r)) = _
    rw [modMTateTwistH0EquivZMod_cup, AddEquiv.apply_symm_apply, one_mul]
  mul_one x := by
    ext r; apply (modMTateTwistH0EquivZMod F (p ^ r)).injective
    change modMTateTwistH0EquivZMod F (p ^ r) ((modMTateTwistMulPairing F (p ^ r) 0 0).cup 0 0
      (x.proj r) ((modMTateTwistH0EquivZMod F (p ^ r)).symm 1)) = _
    rw [modMTateTwistH0EquivZMod_cup, AddEquiv.apply_symm_apply, mul_one]
  mul_comm x y := by
    ext r; apply (modMTateTwistH0EquivZMod F (p ^ r)).injective
    change modMTateTwistH0EquivZMod F (p ^ r) ((modMTateTwistMulPairing F (p ^ r) 0 0).cup 0 0
      (x.proj r) (y.proj r)) = modMTateTwistH0EquivZMod F (p ^ r)
        ((modMTateTwistMulPairing F (p ^ r) 0 0).cup 0 0 (y.proj r) (x.proj r))
    rw [modMTateTwistH0EquivZMod_cup, modMTateTwistH0EquivZMod_cup, mul_comm]
  left_distrib x y z := by
    ext r; change (padicTateCohomologyCup F 0 0 0 0 x (y + z)).proj r =
      (padicTateCohomologyCup F 0 0 0 0 x y + padicTateCohomologyCup F 0 0 0 0 x z).proj r
    rw [map_add, PadicTateCohomologyClass.proj_add]
  right_distrib x y z := by
    ext r; change (padicTateCohomologyCup F 0 0 0 0 (x + y) z).proj r =
      (padicTateCohomologyCup F 0 0 0 0 x z + padicTateCohomologyCup F 0 0 0 0 y z).proj r
    rw [map_add, AddMonoidHom.add_apply, PadicTateCohomologyClass.proj_add]
  zero_mul x := by
    ext r; change (padicTateCohomologyCup F 0 0 0 0 0 x).proj r = 0; simp
  mul_zero x := by
    ext r; change (padicTateCohomologyCup F 0 0 0 0 x 0).proj r = 0; simp

end ProjectiveSystemAndDegreeZero

section ProjRingHom

/-- Level-$r$ ring homomorphism `PadicTateCohomologyClass F p 0 0 →+* ZMod (p ^ r)`. -/
noncomputable def PadicTateCohomologyClass.projRingHom (F : Type u) [Field F]
    (p : ℕ) [NeZero p] (r : ℕ) :
    PadicTateCohomologyClass F p 0 0 →+* ZMod (p ^ r) where
  toFun x := modMTateTwistH0EquivZMod F (p ^ r) (x.proj r)
  map_one' := by
    change modMTateTwistH0EquivZMod F (p ^ r) ((modMTateTwistH0EquivZMod F (p ^ r)).symm 1) = 1
    exact AddEquiv.apply_symm_apply _ 1
  map_mul' x y := by
    change modMTateTwistH0EquivZMod F (p ^ r) ((padicTateCohomologyCup F 0 0 0 0 x y).proj r) = _
    rw [padicTateCohomologyCup_proj, modMTateTwistH0EquivZMod_cup]
  map_zero' := by
    change modMTateTwistH0EquivZMod F (p ^ r)
      ((0 : PadicTateCohomologyClass F p 0 0).proj r) = 0
    simp
  map_add' x y := by
    change modMTateTwistH0EquivZMod F (p ^ r) ((x + y).proj r) = _
    simp

/-- Compatibility of `PadicTateCohomologyClass.projRingHom` with `ZMod.castHom` across levels
$r \le s$. -/
theorem PadicTateCohomologyClass.projRingHom_compat (F : Type u) [Field F]
    {p : ℕ} [NeZero p] {r s : ℕ} (hrs : r ≤ s)
    (x : PadicTateCohomologyClass F p 0 0) :
    ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r))
        (PadicTateCohomologyClass.projRingHom F p s x) =
      PadicTateCohomologyClass.projRingHom F p r x := by
  change ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r))
      (modMTateTwistH0EquivZMod F (p ^ s) (x.proj s)) =
    modMTateTwistH0EquivZMod F (p ^ r) (x.proj r)
  rw [← modMTateTwistH0EquivZMod_proj F hrs (x.proj s), x.compat hrs]

/-- Commutativity of `PadicTateCohomologyClass.projRingHom` with the splitting Chern classes
`AlgebraicTopology.chernClass`. -/
theorem chernClass_padicTate_proj (F : Type u) [Field F] {p : ℕ} [NeZero p]
    {ι : Type*} [Fintype ι] (x : ι → PadicTateCohomologyClass F p 0 0) (r i : ℕ) :
    PadicTateCohomologyClass.projRingHom F p r (chernClass x i) =
      chernClass (fun j ↦ PadicTateCohomologyClass.projRingHom F p r (x j)) i :=
  map_chernClass (PadicTateCohomologyClass.projRingHom F p r) x i

end ProjRingHom

/-! ### 4. $p$-Adic Kummer and $\mathrm{GL}_N$ First Chern Classes -/

section PadicKummerAndGL

variable (F : Type u) [Field F]

private theorem padicTateCohomologyProj_kummerFirstChern {p : ℕ} [NeZero p]
    (hp : IsUnit (p : F)) {r s : ℕ} (hrs : r ≤ s) (u : Fˣ) :
    padicTateCohomologyProj F 1 1 hrs
        (Multiplicative.toAdd (kummerFirstChern F (p ^ s) (by simpa using hp.pow s) u)) =
      Multiplicative.toAdd (kummerFirstChern F (p ^ r) (by simpa using hp.pow r) u) := by
  let ψ : TauCeti.KummerCoeff F (p ^ s) →+[AbsoluteGaloisGroup F] TauCeti.KummerCoeff F (p ^ r) :=
    TauCeti.kummerCoeffPow F (pow_dvd_pow p hrs)
  let ψTop :
      TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F (p ^ s)) ⟶
        TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F (p ^ r)) :=
    TauCeti.ofDiscreteModuleMap ψ.toAddMonoidHom.toIntLinearMap (fun g x ↦ ψ.map_smul g x)
  have h1 :
      (modMTateTwistPowTransition F (p := p) 1 hrs) ≫ (modMTateTwistOneIso F (p ^ r)).hom =
        (modMTateTwistOneIso F (p ^ s)).hom ≫ ψTop := by
    apply TopRep.hom_ext
    ext (x : ModMTateTwist F (p ^ s) 1)
    change (modMTateTwistOneIso F (p ^ r)).hom.hom
        ((modMTateTwistPowTransition F (p := p) 1 hrs).hom x) =
      ψTop.hom ((modMTateTwistOneIso F (p ^ s)).hom.hom x)
    have hL2 : ∀ y : ModMTateTwist F (p ^ r) 1,
        (modMTateTwistOneIso F (p ^ r)).hom.hom y = modMTateTwistOneAddEquiv F (p ^ r) y :=
      fun y ↦ modMTateTwistOneIso_hom_hom_apply F (p ^ r) y
    have hR1 : ∀ z : ModMTateTwist F (p ^ s) 1,
        (modMTateTwistOneIso F (p ^ s)).hom.hom z = modMTateTwistOneAddEquiv F (p ^ s) z :=
      fun z ↦ modMTateTwistOneIso_hom_hom_apply F (p ^ s) z
    have hR2 : ∀ w : TauCeti.KummerCoeff F (p ^ s), ψTop.hom w = ψ w :=
      fun w ↦ TauCeti.ofDiscreteModuleMap_hom_apply _ _ w
    have heq : modMTateTwistOneAddEquiv F (p ^ r)
        ((modMTateTwistPowTransition F (p := p) 1 hrs).hom x) =
      ψ (modMTateTwistOneAddEquiv F (p ^ s) x) := by
      induction x using ModMTateTwist.induction_on with
      | smul_tprod a f =>
        rw [modMTateTwistPowTransition_hom_smul_tprod]
        let b : ZMod (p ^ r) := ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r)) a
        have hb : b • ModMTateTwist.tprod F (fun i ↦ ψ (f i)) =
            (b.val : ℕ) • ModMTateTwist.tprod F (fun i ↦ ψ (f i)) := by
          rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ r)) b.val _, ZMod.natCast_zmod_val]
        have ha : a • ModMTateTwist.tprod F f =
            (a.val : ℕ) • ModMTateTwist.tprod F f := by
          rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ s)) a.val _, ZMod.natCast_zmod_val]
        change modMTateTwistOneAddEquiv F (p ^ r)
            (b • ModMTateTwist.tprod F (fun i ↦ ψ (f i))) =
          ψ (modMTateTwistOneAddEquiv F (p ^ s) (a • ModMTateTwist.tprod F f))
        rw [hb, ha, map_nsmul, map_nsmul, map_nsmul,
          modMTateTwistOneAddEquiv_tprod, modMTateTwistOneAddEquiv_tprod]
        have hba : (b.val : ZMod (p ^ r)) = (a.val : ZMod (p ^ r)) := by
          have hca : a = ((a.val : ℕ) : ZMod (p ^ s)) := (ZMod.natCast_zmod_val a).symm
          calc (b.val : ZMod (p ^ r))
              = b := ZMod.natCast_zmod_val b
            _ = ZMod.castHom (pow_dvd_pow p hrs) (ZMod (p ^ r)) ((a.val : ℕ) : ZMod (p ^ s)) := by
              conv_lhs => dsimp only [b]; rw [hca]
            _ = (a.val : ZMod (p ^ r)) := map_natCast _ a.val
        rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ r)) b.val (ψ (f 0)),
          ← Nat.cast_smul_eq_nsmul (ZMod (p ^ r)) a.val (ψ (f 0)), hba]
      | add x₁ x₂ hx₁ hx₂ =>
        have hhom : (modMTateTwistPowTransition F (p := p) 1 hrs).hom (x₁ + x₂) =
            (modMTateTwistPowTransition F (p := p) 1 hrs).hom x₁ +
              (modMTateTwistPowTransition F (p := p) 1 hrs).hom x₂ :=
          (modMTateTwistPowTransition F (p := p) 1 hrs).hom.toLinearMap.map_add x₁ x₂
        have hl : modMTateTwistOneAddEquiv F (p ^ r)
            ((modMTateTwistPowTransition F (p := p) 1 hrs).hom (x₁ + x₂)) =
            modMTateTwistOneAddEquiv F (p ^ r)
              ((modMTateTwistPowTransition F (p := p) 1 hrs).hom x₁) +
            modMTateTwistOneAddEquiv F (p ^ r)
              ((modMTateTwistPowTransition F (p := p) 1 hrs).hom x₂) :=
          hhom ▸ (modMTateTwistOneAddEquiv F (p ^ r)).map_add _ _
        have hr : ψ (modMTateTwistOneAddEquiv F (p ^ s) (x₁ + x₂)) =
            ψ (modMTateTwistOneAddEquiv F (p ^ s) x₁) +
              ψ (modMTateTwistOneAddEquiv F (p ^ s) x₂) := by
          rw [(modMTateTwistOneAddEquiv F (p ^ s)).map_add x₁ x₂, ψ.map_add]
        exact hl.trans ((congrArg₂ (· + ·) hx₁ hx₂).trans hr.symm)
    exact (hL2 _).trans (heq.trans (by rw [← hR2, ← hR1]))
  have hinv :
      (modMTateTwistOneIso F (p ^ s)).inv ≫ modMTateTwistPowTransition F (p := p) 1 hrs =
        ψTop ≫ (modMTateTwistOneIso F (p ^ r)).inv := by
    calc (modMTateTwistOneIso F (p ^ s)).inv ≫ modMTateTwistPowTransition F (p := p) 1 hrs
        = ((modMTateTwistOneIso F (p ^ s)).inv ≫
            (modMTateTwistPowTransition F (p := p) 1 hrs ≫ (modMTateTwistOneIso F (p ^ r)).hom)) ≫
            (modMTateTwistOneIso F (p ^ r)).inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = ((modMTateTwistOneIso F (p ^ s)).inv ≫
            ((modMTateTwistOneIso F (p ^ s)).hom ≫ ψTop)) ≫
            (modMTateTwistOneIso F (p ^ r)).inv := by rw [h1]
      _ = ψTop ≫ (modMTateTwistOneIso F (p ^ r)).inv := by
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [padicTateCohomologyProj_def, kummerFirstChern_def, kummerFirstChern_def]
  have hcomp1 :
      TauCeti.ContinuousCohomology.coeffMap (modMTateTwistPowTransition F (p := p) 1 hrs) 1
          (TauCeti.ContinuousCohomology.coeffMap (modMTateTwistOneIso F (p ^ s)).inv 1
            (Multiplicative.toAdd
              (TauCeti.kummerMapCanonical F (p ^ s) (by simpa using hp.pow s) u))) =
        (TauCeti.ContinuousCohomology.coeffMap (modMTateTwistOneIso F (p ^ s)).inv 1 ≫
          TauCeti.ContinuousCohomology.coeffMap
            (modMTateTwistPowTransition F (p := p) 1 hrs) 1)
          (Multiplicative.toAdd
            (TauCeti.kummerMapCanonical F (p ^ s) (by simpa using hp.pow s) u)) := rfl
  rw [hcomp1, ← TauCeti.ContinuousCohomology.coeffMap_comp, hinv,
    TauCeti.ContinuousCohomology.coeffMap_comp]
  change TauCeti.ContinuousCohomology.coeffMap (modMTateTwistOneIso F (p ^ r)).inv 1
      (TauCeti.ContinuousCohomology.coeffMap ψTop 1
        (Multiplicative.toAdd
          (TauCeti.kummerMapCanonical F (p ^ s) (by simpa using hp.pow s) u))) =
    TauCeti.ContinuousCohomology.coeffMap (modMTateTwistOneIso F (p ^ r)).inv 1
      (Multiplicative.toAdd (TauCeti.kummerMapCanonical F (p ^ r) (by simpa using hp.pow r) u))
  congr 1
  rw [TauCeti.explicitIso_kummerMap, TauCeti.explicitIso_kummerMap,
    TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology_coeffMap]
  congr 1
  exact TauCeti.explicitCoeff1_kummerCoeffPow_kummerMap
    (by simpa using hp.pow s) (pow_dvd_pow p hrs) u

/-- Compatible **$p$-adic Kummer first Chern class** $c_{1, p}^{\mathrm{ét}}(u) \in
\varprojlim_r H_{\mathrm{cont}}^1(G_F, \mu_{p^r}^{\otimes 1})$ for $u \in F^\times$ when
$p \in F^\times$. -/
noncomputable def kummerPadicFirstChern (p : ℕ) [NeZero p] (hp : IsUnit (p : F)) :
    Fˣ →* Multiplicative (PadicTateCohomologyClass F p 1 1) where
  toFun u := Multiplicative.ofAdd
    { proj r := Multiplicative.toAdd (kummerFirstChern F (p ^ r) (by simpa using hp.pow r) u)
      compat r s hrs := padicTateCohomologyProj_kummerFirstChern F hp hrs u }
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext r
    change Multiplicative.toAdd (kummerFirstChern F (p ^ r) (by simpa using hp.pow r) 1) = 0
    rw [map_one, toAdd_one]
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    ext r
    change Multiplicative.toAdd (kummerFirstChern F (p ^ r) (by simpa using hp.pow r) (u * v)) =
      Multiplicative.toAdd (kummerFirstChern F (p ^ r) (by simpa using hp.pow r) u) +
        Multiplicative.toAdd (kummerFirstChern F (p ^ r) (by simpa using hp.pow r) v)
    rw [kummerFirstChern_mul]

@[simp, grind =] theorem kummerPadicFirstChern_proj (p : ℕ) [NeZero p] (hp : IsUnit (p : F))
    (u : Fˣ) (r : ℕ) :
    (Multiplicative.toAdd (kummerPadicFirstChern F p hp u)).proj r =
      Multiplicative.toAdd (kummerFirstChern F (p ^ r) (by simpa using hp.pow r) u) := by rfl

/-- Exact kernel characterization of `kummerPadicFirstChern`: $c_{1,p}^{\mathrm{ét}}(u) = 1$ if
and only if $u$ is a $p^r$-th power in $F^\times$ for every $r \in \mathbb{N}$. -/
theorem kummerPadicFirstChern_eq_one_iff (p : ℕ) [NeZero p] (hp : IsUnit (p : F)) (u : Fˣ) :
    kummerPadicFirstChern F p hp u = 1 ↔ ∀ r : ℕ, ∃ v : Fˣ, v ^ (p ^ r) = u := by
  constructor
  · intro h1 r
    have hproj := congrArg (fun c ↦ (Multiplicative.toAdd c).proj r) h1
    rw [kummerPadicFirstChern_proj, toAdd_one, PadicTateCohomologyClass.proj_zero] at hproj
    exact (kummerFirstChern_eq_one_iff F (p ^ r) (by simpa using hp.pow r) u).mp
      (Multiplicative.toAdd.injective (hproj.trans toAdd_one.symm))
  · intro hall
    apply Multiplicative.toAdd.injective
    ext r
    rw [kummerPadicFirstChern_proj, toAdd_one, PadicTateCohomologyClass.proj_zero]
    have h1 := (kummerFirstChern_eq_one_iff F (p ^ r) (by simpa using hp.pow r) u).mpr (hall r)
    exact (congrArg Multiplicative.toAdd h1).trans toAdd_one

/-- Levelwise surjectivity of `kummerPadicFirstChern`: at every level $r$, every class in
$H_{\mathrm{cont}}^1(G_F, \mu_{p^r}^{\otimes 1})$ lifts to `kummerPadicFirstChern F p hp u`. -/
theorem kummerPadicFirstChern_proj_surjective (p : ℕ) [NeZero p] (hp : IsUnit (p : F))
    (r : ℕ) :
    Function.Surjective (fun u : Fˣ ↦
      (Multiplicative.toAdd (kummerPadicFirstChern F p hp u)).proj r) := fun c ↦ by
  obtain ⟨u, hu⟩ := kummerFirstChern_surjective F (p ^ r) (by simpa using hp.pow r)
    (Multiplicative.ofAdd c)
  exact ⟨u, (kummerPadicFirstChern_proj F p hp u r).trans
    ((congrArg Multiplicative.toAdd hu).trans (toAdd_ofAdd c))⟩

/-- **Inverse-limit Kummer isomorphism** in $H_{\mathrm{cont}}^1(G_F, \mathbb{Z}_p(1))$: every
$p$-adic continuous Tate cohomology class `c : PadicTateCohomologyClass F p 1 1` corresponds
uniquely to a compatible projective family in $\varprojlim_r F^\times / (F^\times)^{p^r}$. -/
theorem padicTateH1_existsUnique_powerClassLimit (p : ℕ) [NeZero p] (hp : IsUnit (p : F))
    (c : PadicTateCohomologyClass F p 1 1) :
    ∃! x : ∀ r : ℕ, TauCeti.powerClassQuotient Fˣ (p ^ r),
      (∀ ⦃r s : ℕ⦄ (hrs : r ≤ s),
        QuotientGroup.lift (TauCeti.powerSubgroup Fˣ (p ^ s))
            (QuotientGroup.mk' (TauCeti.powerSubgroup Fˣ (p ^ r)))
            (fun u hu ↦ by
              rw [MonoidHom.mem_ker, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
                TauCeti.mem_powerSubgroup_iff]
              rw [TauCeti.mem_powerSubgroup_iff] at hu
              obtain ⟨v, rfl⟩ := hu
              exact ⟨v ^ (p ^ (s - r)), by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hrs]⟩)
            (x s) = x r) ∧
        ∀ r : ℕ,
          kummerFirstChernEquiv F (p ^ r) (by simpa using hp.pow r) (x r) =
            Multiplicative.ofAdd (c.proj r) := by
  let x : ∀ r : ℕ, TauCeti.powerClassQuotient Fˣ (p ^ r) :=
    fun r ↦ (kummerFirstChernEquiv F (p ^ r) (by simpa using hp.pow r)).symm
      (Multiplicative.ofAdd (c.proj r))
  refine ⟨x, ⟨fun r s hrs ↦ ?_, fun r ↦ ?_⟩, fun y hy ↦ ?_⟩
  · obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (x s)
    rw [← hu, QuotientGroup.lift_mk']
    apply (kummerFirstChernEquiv F (p ^ r) (by simpa using hp.pow r)).injective
    have hproj :
        padicTateCohomologyProj F 1 1 hrs
            (Multiplicative.toAdd (kummerFirstChern F (p ^ s) (by simpa using hp.pow s) u)) =
          Multiplicative.toAdd (kummerFirstChern F (p ^ r) (by simpa using hp.pow r) u) :=
      padicTateCohomologyProj_kummerFirstChern F hp hrs u
    have hcs : kummerFirstChern F (p ^ s) (by simpa using hp.pow s) u =
        Multiplicative.ofAdd (c.proj s) := by
      rw [← kummerFirstChernEquiv_mk, hu]
      exact (kummerFirstChernEquiv F (p ^ s) (by simpa using hp.pow s)).apply_symm_apply _
    have hcr : kummerFirstChern F (p ^ r) (by simpa using hp.pow r) u =
        Multiplicative.ofAdd (c.proj r) := by
      apply Multiplicative.toAdd.injective
      rw [← hproj, hcs, toAdd_ofAdd, c.compat hrs, toAdd_ofAdd]
    change kummerFirstChernEquiv F (p ^ r) (by simpa using hp.pow r) (QuotientGroup.mk u) =
      kummerFirstChernEquiv F (p ^ r) (by simpa using hp.pow r) (x r)
    rw [kummerFirstChernEquiv_mk, hcr]
    exact ((kummerFirstChernEquiv F (p ^ r) (by simpa using hp.pow r)).apply_symm_apply _).symm
  · exact (kummerFirstChernEquiv F (p ^ r) (by simpa using hp.pow r)).apply_symm_apply _
  · funext r
    apply (kummerFirstChernEquiv F (p ^ r) (by simpa using hp.pow r)).injective
    rw [hy.2 r, MulEquiv.apply_symm_apply]

/-- Universal **$p$-adic general-linear first Chern class** $c_{1,p}^{\mathrm{ét}} :
\mathrm{GL}_N(F) \to_* \mathrm{Multiplicative}(H_{\mathrm{cont}}^1(G_F, \mathbb{Z}_p(1)))$. -/
noncomputable def glPadicFirstChern (p N : ℕ) [NeZero p] (hp : IsUnit (p : F)) :
    GL (Fin N) F →* Multiplicative (PadicTateCohomologyClass F p 1 1) :=
  (kummerPadicFirstChern F p hp).comp Matrix.GeneralLinearGroup.det

theorem glPadicFirstChern_def (p N : ℕ) [NeZero p] (hp : IsUnit (p : F)) (A : GL (Fin N) F) :
    glPadicFirstChern F p N hp A =
      kummerPadicFirstChern F p hp (Matrix.GeneralLinearGroup.det A) := by rfl

/-- Projecting `glPadicFirstChern` to level $r$ recovers `glFirstChern F (p ^ r) N`. -/
@[simp, grind =] theorem glPadicFirstChern_proj (p N : ℕ) [NeZero p] (hp : IsUnit (p : F))
    (A : GL (Fin N) F) (r : ℕ) :
    (Multiplicative.toAdd (glPadicFirstChern F p N hp A)).proj r =
      Multiplicative.toAdd (glFirstChern F (p ^ r) N (by simpa using hp.pow r) A) := by rfl

/-- Compatibility of `glPadicFirstChern` with `padicTateCohomologyProj` across levels $r \le s$. -/
theorem glPadicFirstChern_proj_compat {p N : ℕ} [NeZero p] (hp : IsUnit (p : F))
    {r s : ℕ} (hrs : r ≤ s) (A : GL (Fin N) F) :
    padicTateCohomologyProj F 1 1 hrs
        (Multiplicative.toAdd (glFirstChern F (p ^ s) N (by simpa using hp.pow s) A)) =
      Multiplicative.toAdd (glFirstChern F (p ^ r) N (by simpa using hp.pow r) A) :=
  (Multiplicative.toAdd (glPadicFirstChern F p N hp A)).compat hrs

/-- Stabilization invariance of `glPadicFirstChern` along `TauCeti.stabilizeGL`. -/
theorem glPadicFirstChern_stabilizeGL_eq {p r s : ℕ} [NeZero p] (hp : IsUnit (p : F))
    (hrs : r ≤ s) (A : GL (Fin r) F) :
    glPadicFirstChern F p s hp (TauCeti.stabilizeGL F hrs A) = glPadicFirstChern F p r hp A := by
  rw [glPadicFirstChern_def, TauCeti.det_stabilizeGL, glPadicFirstChern_def]

end PadicKummerAndGL

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `PadicTateCohomologyClass`: the inverse-limit system of constant $1$
classes in degree $0$ gives a nontrivial element of `PadicTateCohomologyClass ℚ 2 0 0`. -/
theorem padicTateCohomologyClass_nontrivial_deg0 :
    Nontrivial (PadicTateCohomologyClass ℚ 2 0 0) := by
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have h1 : PadicTateCohomologyClass.projRingHom ℚ 2 1 (1 : PadicTateCohomologyClass ℚ 2 0 0) =
      PadicTateCohomologyClass.projRingHom ℚ 2 1 0 := congrArg _ h10
  rw [map_one, map_zero] at h1
  exact absurd h1 (by decide)

/-- Non-vacuity witness for $p$-adic cup products and splitting-principle Chern classes in
`PadicTateCohomologyClass ℚ 2 0 0`. -/
theorem chernClass_padicTate_nontrivial :
    let x : Fin 2 → PadicTateCohomologyClass ℚ 2 0 0 := ![1, 2]
    PadicTateCohomologyClass.projRingHom ℚ 2 2 (chernClass x 1) = (3 : ZMod 4) ∧
      PadicTateCohomologyClass.projRingHom ℚ 2 2 (chernClass x 2) = (2 : ZMod 4) ∧
      chernClass x 3 = 0 := by
  refine ⟨?_, ?_, chernClass_eq_zero_of_card_lt _ (by decide)⟩
  · rw [chernClass_padicTate_proj, chernClass_one, firstChernClass_def, Fin.sum_univ_two]
    rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, map_ofNat]
    decide
  · rw [chernClass_padicTate_proj]
    have hcard := chernClass_card
      (fun j : Fin 2 ↦ PadicTateCohomologyClass.projRingHom ℚ 2 2 (![1, 2] j))
    simp only [Fintype.card_fin] at hcard
    rw [hcard, topChernClass_def, Fin.prod_univ_two]
    simp [map_ofNat]

end Witnesses

end NumberTheory.SouleEtaleChernMultiplicativity
