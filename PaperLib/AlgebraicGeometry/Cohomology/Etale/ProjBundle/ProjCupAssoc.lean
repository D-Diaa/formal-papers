/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.ProjHyperplanePurity

import Mathlib.RingTheory.Polynomial.Basic

/-!
# Associativity of Étale Tate-Twist Cup Products and Punctured Open Restriction

Unconditional small-étale cohomology foundations under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. **Tate-twist & cup-product associativity** (`TateCupAssociativity`): geometric-stalk proof of
   associativity of `smallEtaleTateTwistModAddIso` across the monoidal associator, yielding full
   associativity $(\alpha \smile \beta) \smile \gamma = \alpha \smile (\beta \smile \gamma)$ of
   the small-étale Tate-twist cup product `etaleTateCup`.
2. **Universal Laurent root-of-unity invariance & punctured open restriction**
   (`LaurentRootsAndOpenRestrict`): proves $\mu_n(B) \xrightarrow{\sim} \mu_n(B[T, T^{-1}])$ and
   $\mu_n(B[X]) \xrightarrow{\sim} \mu_n(B[X]_X)$ for every commutative ring $B$ with
   $n \in B^\times$, and deduces the isomorphism
   $\pi_{p,*} \mu_n \xrightarrow{\sim} (\pi_p \circ j_W)_* j_W^* \mu_n$ on punctured projective
   space $\mathbb{P}^d_R \setminus \{[0:\dots:0:1]\}$.

## References
* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2–3, LNM **270, 305**, 1972–1973.
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Ch. III & Ch. V–VI.
-/

public noncomputable section
open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open HomogeneousLocalization TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open TauCeti.CategoryTheory PaperLib.AlgebraicGeometry.Cohomology.Etale
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open scoped Polynomial LaurentPolynomial TensorProduct PaperLib ZeroObject BigOperators
universe u
namespace PaperLib

/-! ### 1. Associativity of Tate-Twist Addition and Étale Cup Product -/
section TateCupAssociativity

private lemma eq_of_forall_etaleStalk_eq_cup {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {F G : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)} {φ ψ : F ⟶ G}
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      (etaleStalk Λ s).map φ = (etaleStalk Λ s).map ψ) : φ = ψ := by
  ext U x; refine eq_of_forall_toPresheafFiber_eq G U.unop _ _ fun Ω _ _ q ↦ ?_
  have h1 := ConcreteCategory.congr_hom
    ((Scheme.pointSmallEtale (q ≫ U.unop.hom)).toPresheafFiber_naturality φ.hom U.unop
      (Over.homMk q rfl)) x
  have h2 := ConcreteCategory.congr_hom
    ((Scheme.pointSmallEtale (q ≫ U.unop.hom)).toPresheafFiber_naturality ψ.hom U.unop
      (Over.homMk q rfl)) x
  simp only [ConcreteCategory.comp_apply] at h1 h2
  exact h1.symm.trans ((ConcreteCategory.congr_hom (h Ω (q ≫ U.unop.hom)) _).trans h2)

private lemma moduleTensorPower_eq_smul_diag_cup {Λ : Type u} [CommRing Λ]
    {M : ModuleCat.{u} Λ} (x : M) (hx : ∀ y : M, ∃ m : ℕ, m • x = y) :
    ∀ (k : ℕ) (z : moduleTensorPower M k), ∃ c : Λ, c • moduleTensorPowerDiag x k = z
  | 0, z => let z' : Λ := z; ⟨z', (smul_eq_mul z' (1 : Λ)).trans (mul_one z')⟩
  | k + 1, z => by
      have hspan : ∀ w : TensorProduct Λ (moduleTensorPower M k) M,
          ∃ c : Λ, c • (moduleTensorPowerDiag x k ⊗ₜ[Λ] x) = w := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul a b =>
          obtain ⟨c₁, rfl⟩ := moduleTensorPower_eq_smul_diag_cup x hx k a
          obtain ⟨m, rfl⟩ := hx b
          exact ⟨c₁ * (m : Λ), by
            rw [← Nat.cast_smul_eq_nsmul Λ m x, TensorProduct.smul_tmul_smul]⟩
        | add _ _ h₁ h₂ =>
          obtain ⟨c₁, rfl⟩ := h₁; obtain ⟨c₂, rfl⟩ := h₂
          exact ⟨c₁ + c₂, add_smul c₁ c₂ _⟩
      exact hspan z

private lemma moduleTensorPowerMapIso_diag_cup {Λ : Type u} [CommRing Λ] {M N : ModuleCat.{u} Λ}
    (e : M ≅ N) (x : M) : ∀ k : ℕ,
    (moduleTensorPowerMapIso e k).hom (moduleTensorPowerDiag x k) =
      moduleTensorPowerDiag (e.hom x) k
  | 0 => rfl
  | k + 1 => by
      rw [moduleTensorPowerMapIso_succ, moduleTensorPowerDiag_succ, moduleTensorPowerDiag_succ]
      exact congrArg (· ⊗ₜ[Λ] e.hom x) (moduleTensorPowerMapIso_diag_cup e x k)

private lemma etaleStalk_sheafTensorPowerAddIso_diag_cup {S : Scheme.{u}} {Λ : Type u}
    [CommRing Λ] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (x : (etaleStalk Λ s).obj F) (a : ℕ) :
    ∀ b : ℕ,
    (((etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ (etaleStalkSheafTensorPowerIso s F b).inv) ≫
      Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a) (sheafTensorPower F b) ≫
      (etaleStalk Λ s).map (sheafTensorPowerAddIso F a b).hom ≫
      (etaleStalkSheafTensorPowerIso s F (a + b)).hom)
      (moduleTensorPowerDiag x a ⊗ₜ[Λ] moduleTensorPowerDiag x b) =
    moduleTensorPowerDiag x (a + b)
  | 0 => by
      change (((etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ
            (Functor.Monoidal.εIso (etaleStalk Λ s)).hom) ≫
          Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a) (𝟙_ _) ≫
          (etaleStalk Λ s).map (ρ_ (sheafTensorPower F a)).hom ≫
          (etaleStalkSheafTensorPowerIso s F a).hom)
          (moduleTensorPowerDiag x a ⊗ₜ[Λ] (1 : Λ)) = moduleTensorPowerDiag x a
      have h1 : ((etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ
            (Functor.Monoidal.εIso (etaleStalk Λ s)).hom) ≫
          Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a) (𝟙_ _) ≫
          (etaleStalk Λ s).map (ρ_ (sheafTensorPower F a)).hom ≫
          (etaleStalkSheafTensorPowerIso s F a).hom = (ρ_ _).hom := by
        rw [tensorHom_def, Category.assoc, Functor.Monoidal.εIso_hom,
          ← Category.assoc (Functor.LaxMonoidal.μ (etaleStalk Λ s) _ _),
          ← Category.assoc (_ ◁ _), ← Functor.LaxMonoidal.right_unitality (etaleStalk Λ s),
          rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
      exact (ConcreteCategory.congr_hom h1 _).trans
        ((TensorProduct.rid_tmul (moduleTensorPowerDiag x a) (1 : Λ)).trans (one_smul Λ _))
  | b + 1 => by
      have ih := etaleStalk_sheafTensorPowerAddIso_diag_cup s F x a b
      let G : MonoidalCategory.tensorObj (moduleTensorPower ((etaleStalk Λ s).obj F) a)
          (moduleTensorPower ((etaleStalk Λ s).obj F) b) ⟶
          moduleTensorPower ((etaleStalk Λ s).obj F) (a + b) :=
        ((etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ
          (etaleStalkSheafTensorPowerIso s F b).inv) ≫
        Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a) (sheafTensorPower F b) ≫
        (etaleStalk Λ s).map (sheafTensorPowerAddIso F a b).hom ≫
        (etaleStalkSheafTensorPowerIso s F (a + b)).hom
      have hgoal : (((etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ
            (etaleStalkSheafTensorPowerIso s F (b + 1)).inv) ≫
          Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a)
            (sheafTensorPower F (b + 1)) ≫
          (etaleStalk Λ s).map (sheafTensorPowerAddIso F a (b + 1)).hom ≫
          (etaleStalkSheafTensorPowerIso s F (a + (b + 1))).hom :
          MonoidalCategory.tensorObj (moduleTensorPower ((etaleStalk Λ s).obj F) a)
            (MonoidalCategory.tensorObj (moduleTensorPower ((etaleStalk Λ s).obj F) b)
              ((etaleStalk Λ s).obj F)) ⟶
          MonoidalCategory.tensorObj (moduleTensorPower ((etaleStalk Λ s).obj F) (a + b))
            ((etaleStalk Λ s).obj F)) = (α_ _ _ _).inv ≫ (G ▷ _) := by
        change ((etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ
            (((etaleStalkSheafTensorPowerIso s F b).inv ▷ _) ≫
              (Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F b) F).hom)) ≫
          Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a)
            (sheafTensorPower F b ⊗ F) ≫
          (etaleStalk Λ s).map ((α_ _ _ _).inv ≫ ((sheafTensorPowerAddIso F a b).hom ▷ F)) ≫
          ((Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F (a + b)) F).inv ≫
            ((etaleStalkSheafTensorPowerIso s F (a + b)).hom ▷ _)) = (α_ _ _ _).inv ≫ (G ▷ _)
        dsimp only [G]
        have hμl : (etaleStalk Λ s).map ((sheafTensorPowerAddIso F a b).hom ▷ F) ≫
            (Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F (a + b)) F).inv =
            (Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F a ⊗ sheafTensorPower F b)
              F).inv ≫ ((etaleStalk Λ s).map (sheafTensorPowerAddIso F a b).hom ▷ _) := by
          rw [Iso.comp_inv_eq, Category.assoc]
          exact (Iso.eq_inv_comp _).mpr (Functor.LaxMonoidal.μ_natural_left (etaleStalk Λ s)
            (sheafTensorPowerAddIso F a b).hom F).symm
        have hα : ((etaleStalk Λ s).obj (sheafTensorPower F a) ◁
              Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F b) F) ≫
            Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a)
              (sheafTensorPower F b ⊗ F) ≫
            (etaleStalk Λ s).map (α_ _ _ _).inv ≫
            (Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F a ⊗ sheafTensorPower F b)
              F).inv =
            (α_ _ _ _).inv ≫ (Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F a)
              (sheafTensorPower F b) ▷ _) := by
          rw [← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, ← cancel_epi (α_ _ _ _).hom,
            Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
          have h := congrArg (· ≫ (etaleStalk Λ s).map (α_ _ _ _).inv)
            (Functor.LaxMonoidal.associativity (etaleStalk Λ s) (sheafTensorPower F a)
              (sheafTensorPower F b) F)
          simp only [Category.assoc, ← (etaleStalk Λ s).map_comp, Iso.hom_inv_id,
            (etaleStalk Λ s).map_id, Category.comp_id] at h
          exact h.symm
        have hsplit : (etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ
            (((etaleStalkSheafTensorPowerIso s F b).inv ▷ _) ≫
              (Functor.Monoidal.μIso (etaleStalk Λ s) (sheafTensorPower F b) F).hom) =
            ((etaleStalkSheafTensorPowerIso s F a).inv ⊗ₘ
              ((etaleStalkSheafTensorPowerIso s F b).inv ▷ _)) ≫
              ((etaleStalk Λ s).obj (sheafTensorPower F a) ◁
                Functor.LaxMonoidal.μ (etaleStalk Λ s) (sheafTensorPower F b) F) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]; rfl
        rw [Functor.map_comp, Category.assoc,
          ← Category.assoc ((etaleStalk Λ s).map ((sheafTensorPowerAddIso F a b).hom ▷ F)), hμl,
          hsplit]; simp only [Category.assoc]
        rw [reassoc_of% hα, ← tensorHom_id (etaleStalkSheafTensorPowerIso s F b).inv,
          associator_inv_naturality_assoc, tensorHom_id, ← comp_whiskerRight,
          ← comp_whiskerRight, ← comp_whiskerRight]
      have h1 := ConcreteCategory.congr_hom hgoal
        (moduleTensorPowerDiag x a ⊗ₜ[Λ] (moduleTensorPowerDiag x b ⊗ₜ[Λ] x))
      conv_rhs at h1 =>
        rw [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.associator_inv_apply,
          ModuleCat.MonoidalCategory.whiskerRight_apply]
      exact h1.trans (congrArg (· ⊗ₜ[Λ] x) ih)

private def etaleStalkMuPowIso_cup {S : Scheme.{u}} (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (k : ℕ) :
    let _ := rootsOfUnityZModModule Ω n
    (etaleStalk (ZModLift n) s).obj (sheafTensorPower (smallEtaleMuMod S n) k) ≅
      moduleTensorPower (ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))) k :=
  etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) k ≪≫
    moduleTensorPowerMapIso (etaleStalkMuIso s n hn) k

private lemma etaleStalk_muPowAddIso_diag_cup {S : Scheme.{u}} (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (ζ : rootsOfUnity n Ω) (a b : ℕ) :
    let _ := rootsOfUnityZModModule Ω n
    let M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))
    (((etaleStalkMuPowIso_cup n hn s a).inv ⊗ₘ (etaleStalkMuPowIso_cup n hn s b).inv) ≫
      Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ ≫
      (etaleStalk (ZModLift n) s).map (sheafTensorPowerAddIso (smallEtaleMuMod S n) a b).hom ≫
      (etaleStalkMuPowIso_cup n hn s (a + b)).hom)
      (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) a ⊗ₜ[ZModLift n]
        moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) b) =
    moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (a + b) := by
  dsimp only; let _ := rootsOfUnityZModModule Ω n; let e1 := etaleStalkMuIso s n hn
  have hinv (k : ℕ) :
      (moduleTensorPowerMapIso e1 k).inv = (moduleTensorPowerMapIso e1.symm k).hom := by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [moduleTensorPowerMapIso_succ, moduleTensorPowerMapIso_succ]
        simp only [tensorIso_inv, tensorIso_hom]; rw [ih]; rfl
  have hdiag := etaleStalk_sheafTensorPowerAddIso_diag_cup s (smallEtaleMuMod S n)
    (e1.inv (Additive.ofMul ζ)) a b
  dsimp only [etaleStalkMuPowIso_cup, Iso.trans_hom, Iso.trans_inv]
  have hl : ((moduleTensorPowerMapIso e1 a).inv ⊗ₘ (moduleTensorPowerMapIso e1 b).inv)
      (moduleTensorPowerDiag (Additive.ofMul ζ) a ⊗ₜ[ZModLift n]
        moduleTensorPowerDiag (Additive.ofMul ζ) b) =
      moduleTensorPowerDiag (e1.inv (Additive.ofMul ζ)) a ⊗ₜ[ZModLift n]
        moduleTensorPowerDiag (e1.inv (Additive.ofMul ζ)) b :=
    congrArg₂ (· ⊗ₜ[ZModLift n] ·)
      ((ConcreteCategory.congr_hom (hinv a) _).trans (moduleTensorPowerMapIso_diag_cup e1.symm _ a))
      ((ConcreteCategory.congr_hom (hinv b) _).trans (moduleTensorPowerMapIso_diag_cup e1.symm _ b))
  have hassoc : (((moduleTensorPowerMapIso e1 a).inv ≫
          (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) a).inv) ⊗ₘ
        ((moduleTensorPowerMapIso e1 b).inv ≫
          (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) b).inv)) ≫
      Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ ≫
      (etaleStalk (ZModLift n) s).map (sheafTensorPowerAddIso (smallEtaleMuMod S n) a b).hom ≫
      (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) (a + b)).hom ≫
      (moduleTensorPowerMapIso e1 (a + b)).hom =
      ((moduleTensorPowerMapIso e1 a).inv ⊗ₘ (moduleTensorPowerMapIso e1 b).inv) ≫
        (((etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) a).inv ⊗ₘ
            (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) b).inv) ≫
          Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ ≫
          (etaleStalk (ZModLift n) s).map (sheafTensorPowerAddIso (smallEtaleMuMod S n) a b).hom ≫
          (etaleStalkSheafTensorPowerIso s (smallEtaleMuMod S n) (a + b)).hom) ≫
        (moduleTensorPowerMapIso e1 (a + b)).hom := by
    rw [← tensorHom_comp_tensorHom_assoc]; simp only [Category.assoc]
  rw [hassoc, ConcreteCategory.comp_apply, hl, ConcreteCategory.comp_apply, hdiag,
    moduleTensorPowerMapIso_diag_cup]
  exact congrArg (moduleTensorPowerDiag · (a + b))
    ((ConcreteCategory.comp_apply e1.inv e1.hom _).symm.trans (by rw [e1.inv_hom_id]; rfl))

private lemma etaleStalk_totientCancel_inv_diag_cup {S : Scheme.{u}} (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot (ζ.1 : Ω) n) (m : ℕ) : ∀ q : ℕ,
    let _ := rootsOfUnityZModModule Ω n
    let M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))
    ((etaleStalkMuPowIso_cup n hn s m).inv ≫
      (etaleStalk (ZModLift n) s).map (sheafTensorPowerTotientCancel S n hn m q).inv ≫
      (etaleStalkMuPowIso_cup n hn s (m + q * Nat.totient n)).hom)
      (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) m) =
    moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (m + q * Nat.totient n)
  | 0 => by
      dsimp only; let _ := rootsOfUnityZModModule Ω n
      let M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))
      have hcast : ∀ {a : ℕ} (ha : a = m),
          ((etaleStalkMuPowIso_cup n hn s m).inv ≫
            (etaleStalk (ZModLift n) s).map (eqToIso (by rw [ha])).inv ≫
            (etaleStalkMuPowIso_cup n hn s a).hom)
            (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) m) =
          moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) a := by intro a ha; subst ha; simp
      exact hcast (by simp)
  | q + 1 => by
      dsimp only; have ih := etaleStalk_totientCancel_inv_diag_cup n hn s ζ hζ m q
      dsimp only at ih; let _ := rootsOfUnityZModModule Ω n
      let M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))
      let k := m + q * Nat.totient n; let Fk := sheafTensorPower (smallEtaleMuMod S n) k
      have hk : k + Nat.totient n = m + (q + 1) * Nat.totient n := by dsimp [k]; ring
      rw [sheafTensorPowerTotientCancel_succ]
      simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Functor.map_comp, Category.assoc]
      have hstep : ((etaleStalkMuPowIso_cup n hn s k).inv ≫
          (etaleStalk (ZModLift n) s).map (ρ_ Fk).inv ≫
          (etaleStalk (ZModLift n) s).map (Fk ◁ (smallEtaleMuPowTotientIso S n hn).hom) ≫
          (etaleStalk (ZModLift n) s).map
            (sheafTensorPowerAddIso (smallEtaleMuMod S n) k (Nat.totient n)).hom ≫
          (etaleStalkMuPowIso_cup n hn s (k + Nat.totient n)).hom)
          (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) k) =
          moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (k + Nat.totient n) := by
        have hru_inv : (ρ_ ((etaleStalk (ZModLift n) s).obj Fk)).inv ≫
            ((etaleStalk (ZModLift n) s).obj Fk ◁
              (Functor.Monoidal.εIso (etaleStalk (ZModLift n) s)).hom) ≫
            Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) Fk (𝟙_ _) =
            (etaleStalk (ZModLift n) s).map (ρ_ Fk).inv := by
          rw [← cancel_mono ((etaleStalk (ZModLift n) s).map (ρ_ Fk).hom), Category.assoc,
            Category.assoc, Functor.Monoidal.εIso_hom,
            ← Functor.LaxMonoidal.right_unitality (etaleStalk (ZModLift n) s) Fk, Iso.inv_hom_id,
            ← (etaleStalk (ZModLift n) s).map_comp, Iso.inv_hom_id,
            (etaleStalk (ZModLift n) s).map_id]
        have hrew : (etaleStalkMuPowIso_cup n hn s k).inv ≫
            (etaleStalk (ZModLift n) s).map (ρ_ Fk).inv ≫
            (etaleStalk (ZModLift n) s).map (Fk ◁ (smallEtaleMuPowTotientIso S n hn).hom) =
            (ρ_ _).inv ≫
              (𝟙 _ ⊗ₘ ((Functor.Monoidal.εIso (etaleStalk (ZModLift n) s)).hom ≫
                (etaleStalk (ZModLift n) s).map (smallEtaleMuPowTotientIso S n hn).hom ≫
                (etaleStalkMuPowIso_cup n hn s (Nat.totient n)).hom)) ≫
              ((etaleStalkMuPowIso_cup n hn s k).inv ⊗ₘ
                (etaleStalkMuPowIso_cup n hn s (Nat.totient n)).inv) ≫
              Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ := by
          rw [← hru_inv, Category.assoc, Category.assoc, ← Category.assoc _ (ρ_ _).inv,
            rightUnitor_inv_naturality, Category.assoc, ← Functor.LaxMonoidal.μ_natural_right]
          simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
            Category.assoc, Category.comp_id, Category.id_comp, Iso.hom_inv_id, Fk]
        have h1 : (((ρ_ _).inv ≫
            (𝟙 _ ⊗ₘ ((Functor.Monoidal.εIso (etaleStalk (ZModLift n) s)).hom ≫
              (etaleStalk (ZModLift n) s).map (smallEtaleMuPowTotientIso S n hn).hom ≫
              (etaleStalkMuPowIso_cup n hn s (Nat.totient n)).hom)))
            (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) k)) =
            moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) k ⊗ₜ[ZModLift n]
              moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (Nat.totient n) :=
          congrArg (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) k ⊗ₜ[ZModLift n] ·)
            (etaleStalk_smallEtaleMuPowTotientIso_hom S n hn s ζ hζ)
        refine (ConcreteCategory.congr_hom (by
          simpa only [Category.assoc] using congrArg (· ≫ (etaleStalk (ZModLift n) s).map
            (sheafTensorPowerAddIso (smallEtaleMuMod S n) k (Nat.totient n)).hom ≫
            (etaleStalkMuPowIso_cup n hn s (k + Nat.totient n)).hom) hrew : _ =
          ((ρ_ _).inv ≫
              (𝟙 _ ⊗ₘ ((Functor.Monoidal.εIso (etaleStalk (ZModLift n) s)).hom ≫
                (etaleStalk (ZModLift n) s).map (smallEtaleMuPowTotientIso S n hn).hom ≫
                (etaleStalkMuPowIso_cup n hn s (Nat.totient n)).hom))) ≫
            (((etaleStalkMuPowIso_cup n hn s k).inv ⊗ₘ
                (etaleStalkMuPowIso_cup n hn s (Nat.totient n)).inv) ≫
              Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ ≫
              (etaleStalk (ZModLift n) s).map
                (sheafTensorPowerAddIso (smallEtaleMuMod S n) k (Nat.totient n)).hom ≫
              (etaleStalkMuPowIso_cup n hn s (k + Nat.totient n)).hom)) _).trans ?_
        rw [ConcreteCategory.comp_apply, h1]
        exact etaleStalk_muPowAddIso_diag_cup n hn s ζ k (Nat.totient n)
      have hcast : ∀ {a : ℕ} (hab : a = k + Nat.totient n),
          ((etaleStalkMuPowIso_cup n hn s k).inv ≫
            (etaleStalk (ZModLift n) s).map (ρ_ Fk).inv ≫
            (etaleStalk (ZModLift n) s).map (Fk ◁ (smallEtaleMuPowTotientIso S n hn).hom) ≫
            (etaleStalk (ZModLift n) s).map
              (sheafTensorPowerAddIso (smallEtaleMuMod S n) k (Nat.totient n)).hom ≫
            (etaleStalk (ZModLift n) s).map (eqToIso (by rw [hab])).inv ≫
            (etaleStalkMuPowIso_cup n hn s a).hom)
            (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) k) =
          moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) a := by
        intro a hab; subst hab; simpa [Category.assoc, Functor.map_id] using hstep
      refine (ConcreteCategory.congr_hom (by
        simp [Category.assoc, Fk, k] : _ =
          ((etaleStalkMuPowIso_cup n hn s m).inv ≫
            (etaleStalk (ZModLift n) s).map (sheafTensorPowerTotientCancel S n hn m q).inv ≫
            (etaleStalkMuPowIso_cup n hn s k).hom) ≫
          ((etaleStalkMuPowIso_cup n hn s k).inv ≫
            (etaleStalk (ZModLift n) s).map (ρ_ Fk).inv ≫
            (etaleStalk (ZModLift n) s).map (Fk ◁ (smallEtaleMuPowTotientIso S n hn).hom) ≫
            (etaleStalk (ZModLift n) s).map
              (sheafTensorPowerAddIso (smallEtaleMuMod S n) k (Nat.totient n)).hom ≫
            (etaleStalk (ZModLift n) s).map (eqToIso (by rw [hk.symm])).inv ≫
            (etaleStalkMuPowIso_cup n hn s (m + (q + 1) * Nat.totient n)).hom)) _).trans ?_
      rw [ConcreteCategory.comp_apply, ih]; exact hcast hk.symm

private lemma etaleStalk_smallEtaleTateTwistModAddIso_gen_cup {S : Scheme.{u}} (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot (ζ.1 : Ω) n) (i j : ℤ) :
    let _ := rootsOfUnityZModModule Ω n
    let M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))
    (((etaleStalkMuPowIso_cup n hn s (tateTwistExponent n i)).inv ⊗ₘ
      (etaleStalkMuPowIso_cup n hn s (tateTwistExponent n j)).inv) ≫
      Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) (smallEtaleTateTwistMod S n i)
        (smallEtaleTateTwistMod S n j) ≫
      (etaleStalk (ZModLift n) s).map (smallEtaleTateTwistModAddIso S n hn i j).hom ≫
      (etaleStalkMuPowIso_cup n hn s (tateTwistExponent n (i + j))).hom)
      (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (tateTwistExponent n i) ⊗ₜ[ZModLift n]
        moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (tateTwistExponent n j)) =
    moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (tateTwistExponent n (i + j)) := by
  dsimp only; let _ := rootsOfUnityZModModule Ω n
  let M := ModuleCat.of (ZModLift n) (Additive (rootsOfUnity n Ω))
  have hadd := etaleStalk_muPowAddIso_diag_cup n hn s ζ (tateTwistExponent n i)
    (tateTwistExponent n j)
  have hinv := etaleStalk_totientCancel_inv_diag_cup n hn s ζ hζ
    (tateTwistExponent n (i + j)) (tateTwistQuotient i j)
  dsimp only at hadd hinv; have hexp := tateTwistExponent_add n i j
  have hcan : ((etaleStalkMuPowIso_cup n hn s
        (tateTwistExponent n (i + j) + tateTwistQuotient i j * Nat.totient n)).inv ≫
      (etaleStalk (ZModLift n) s).map (sheafTensorPowerTotientCancel S n hn
        (tateTwistExponent n (i + j)) (tateTwistQuotient i j)).hom ≫
      (etaleStalkMuPowIso_cup n hn s (tateTwistExponent n (i + j))).hom)
      (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ)
        (tateTwistExponent n (i + j) + tateTwistQuotient i j * Nat.totient n)) =
    moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (tateTwistExponent n (i + j)) := by
    have hid : ((etaleStalkMuPowIso_cup n hn s (tateTwistExponent n (i + j))).inv ≫
        (etaleStalk (ZModLift n) s).map (sheafTensorPowerTotientCancel S n hn
          (tateTwistExponent n (i + j)) (tateTwistQuotient i j)).inv ≫
        (etaleStalkMuPowIso_cup n hn s _).hom) ≫
        ((etaleStalkMuPowIso_cup n hn s _).inv ≫
        (etaleStalk (ZModLift n) s).map (sheafTensorPowerTotientCancel S n hn
          (tateTwistExponent n (i + j)) (tateTwistQuotient i j)).hom ≫
        (etaleStalkMuPowIso_cup n hn s (tateTwistExponent n (i + j))).hom) = 𝟙 _ := by
      simp [Category.assoc, ← Functor.map_comp_assoc]
    rw [← hinv, ← ConcreteCategory.comp_apply, hid]; rfl
  change (((etaleStalkMuPowIso_cup n hn s (tateTwistExponent n i)).inv ⊗ₘ
      (etaleStalkMuPowIso_cup n hn s (tateTwistExponent n j)).inv) ≫
      Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ ≫
      (etaleStalk (ZModLift n) s).map ((sheafTensorPowerAddIso (smallEtaleMuMod S n)
          (tateTwistExponent n i) (tateTwistExponent n j)).hom ≫
        (eqToIso (congrArg _ hexp)).hom ≫
        (sheafTensorPowerTotientCancel S n hn (tateTwistExponent n (i + j))
          (tateTwistQuotient i j)).hom) ≫
      (etaleStalkMuPowIso_cup n hn s (tateTwistExponent n (i + j))).hom) _ = _
  simp only [Functor.map_comp, Category.assoc]
  have hcast : ∀ {b : ℕ} (hab : tateTwistExponent n i + tateTwistExponent n j = b),
      (((etaleStalkMuPowIso_cup n hn s (tateTwistExponent n i)).inv ⊗ₘ
        (etaleStalkMuPowIso_cup n hn s (tateTwistExponent n j)).inv) ≫
        Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ ≫
        (etaleStalk (ZModLift n) s).map
          (sheafTensorPowerAddIso (smallEtaleMuMod S n) (tateTwistExponent n i)
            (tateTwistExponent n j)).hom ≫
        (etaleStalk (ZModLift n) s).map (eqToIso (by rw [hab])).hom ≫
        (etaleStalkMuPowIso_cup n hn s b).hom)
        (moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (tateTwistExponent n i) ⊗ₜ[ZModLift n]
          moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) (tateTwistExponent n j)) =
      moduleTensorPowerDiag (M := M) (Additive.ofMul ζ) b := by
    intro b hab; subst hab; simpa [Category.assoc, Functor.map_id] using hadd
  refine (ConcreteCategory.congr_hom (by
    simp [Category.assoc] : _ =
      (((etaleStalkMuPowIso_cup n hn s (tateTwistExponent n i)).inv ⊗ₘ
          (etaleStalkMuPowIso_cup n hn s (tateTwistExponent n j)).inv) ≫
        Functor.LaxMonoidal.μ (etaleStalk (ZModLift n) s) _ _ ≫
        (etaleStalk (ZModLift n) s).map
          (sheafTensorPowerAddIso (smallEtaleMuMod S n) (tateTwistExponent n i)
            (tateTwistExponent n j)).hom ≫
        (etaleStalk (ZModLift n) s).map (eqToIso (congrArg _ hexp)).hom ≫
        (etaleStalkMuPowIso_cup n hn s (tateTwistExponent n (i + j) +
          tateTwistQuotient i j * Nat.totient n)).hom) ≫
      ((etaleStalkMuPowIso_cup n hn s (tateTwistExponent n (i + j) +
          tateTwistQuotient i j * Nat.totient n)).inv ≫
        (etaleStalk (ZModLift n) s).map
          (sheafTensorPowerTotientCancel S n hn (tateTwistExponent n (i + j))
            (tateTwistQuotient i j)).hom ≫
        (etaleStalkMuPowIso_cup n hn s (tateTwistExponent n (i + j))).hom)) _).trans ?_
  rw [ConcreteCategory.comp_apply, hcast hexp]; exact hcan

/-- **Associativity of Tate-twist addition**:
$(\mu_n^{\otimes i} \otimes \mu_n^{\otimes j}) \otimes \mu_n^{\otimes k} \cong
\mu_n^{\otimes ((i+j)+k)}$ agrees with
$\mu_n^{\otimes i} \otimes (\mu_n^{\otimes j} \otimes \mu_n^{\otimes k}) \cong
\mu_n^{\otimes (i+(j+k))}$ across the monoidal associator $\alpha$ and `add_assoc`. -/
theorem smallEtaleTateTwistModAddIso_assoc {S : Scheme.{u}} (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Γ(S, ⊤))) (i j k : ℤ) :
    ((smallEtaleTateTwistModAddIso S n hn i j).hom ▷ smallEtaleTateTwistMod S n k) ≫
        (smallEtaleTateTwistModAddIso S n hn (i + j) k).hom ≫
        eqToHom (by rw [add_assoc]) =
      (α_ (smallEtaleTateTwistMod S n i) (smallEtaleTateTwistMod S n j)
        (smallEtaleTateTwistMod S n k)).hom ≫
        (smallEtaleTateTwistMod S n i ◁ (smallEtaleTateTwistModAddIso S n hn j k).hom) ≫
        (smallEtaleTateTwistModAddIso S n hn i (j + k)).hom := by
  refine eq_of_forall_etaleStalk_eq_cup fun Ω _ _ s ↦ ?_
  let Λ := ZModLift.{u} n; let st := etaleStalk Λ s
  let _ := rootsOfUnityZModModule Ω n
  let M := ModuleCat.of Λ (Additive (rootsOfUnity n Ω))
  let Fi := smallEtaleTateTwistMod S n i; let Fj := smallEtaleTateTwistMod S n j
  let Fk := smallEtaleTateTwistMod S n k
  let Fij := smallEtaleTateTwistMod S n (i + j); let Fjk := smallEtaleTateTwistMod S n (j + k)
  let FijkL := smallEtaleTateTwistMod S n ((i + j) + k)
  let FijkR := smallEtaleTateTwistMod S n (i + (j + k))
  let ei : st.obj Fi ≅ moduleTensorPower M (tateTwistExponent n i) :=
    etaleStalkMuPowIso_cup n hn s (tateTwistExponent n i)
  let ej : st.obj Fj ≅ moduleTensorPower M (tateTwistExponent n j) :=
    etaleStalkMuPowIso_cup n hn s (tateTwistExponent n j)
  let ek : st.obj Fk ≅ moduleTensorPower M (tateTwistExponent n k) :=
    etaleStalkMuPowIso_cup n hn s (tateTwistExponent n k)
  let eij : st.obj Fij ≅ moduleTensorPower M (tateTwistExponent n (i + j)) :=
    etaleStalkMuPowIso_cup n hn s (tateTwistExponent n (i + j))
  let ejk : st.obj Fjk ≅ moduleTensorPower M (tateTwistExponent n (j + k)) :=
    etaleStalkMuPowIso_cup n hn s (tateTwistExponent n (j + k))
  let eijkL : st.obj FijkL ≅ moduleTensorPower M (tateTwistExponent n ((i + j) + k)) :=
    etaleStalkMuPowIso_cup n hn s (tateTwistExponent n ((i + j) + k))
  let eijkR : st.obj FijkR ≅ moduleTensorPower M (tateTwistExponent n (i + (j + k))) :=
    etaleStalkMuPowIso_cup n hn s (tateTwistExponent n (i + (j + k)))
  let eSrc : (moduleTensorPower M (tateTwistExponent n i) ⊗
        moduleTensorPower M (tateTwistExponent n j)) ⊗
        moduleTensorPower M (tateTwistExponent n k) ≅ st.obj ((Fi ⊗ Fj) ⊗ Fk) :=
    tensorIso (tensorIso ei.symm ej.symm ≪≫ Functor.Monoidal.μIso st Fi Fj) ek.symm ≪≫
      Functor.Monoidal.μIso st (Fi ⊗ Fj) Fk
  apply (cancel_epi eSrc.hom).mp; apply (cancel_mono eijkR.hom).mp
  have hnΩ : IsUnit (n : Ω) := by
    simpa only [map_natCast] using (hn.map s.appTop.hom).map (Scheme.ΓSpecIso (.of Ω)).hom.hom
  obtain ⟨ζ₀, hζ₀⟩ := exists_isPrimitiveRoot_of_isSepClosed n hnΩ
  let ζ : rootsOfUnity n Ω := ⟨Units.mk0 ζ₀ (hζ₀.ne_zero (NeZero.ne n)),
    (mem_rootsOfUnity n _).mpr (Units.ext hζ₀.pow_eq_one)⟩
  let z : M := Additive.ofMul ζ
  have hcast : ∀ {a b : ℤ} (hab : a = b),
      (etaleStalkMuPowIso_cup n hn s (tateTwistExponent n a)).inv ≫
        st.map (eqToHom (congrArg (smallEtaleTateTwistMod S n) hab)) ≫
        (etaleStalkMuPowIso_cup n hn s (tateTwistExponent n b)).hom =
      eqToHom (congrArg (moduleTensorPower M) (congrArg (tateTwistExponent n) hab)) := by
    rintro a _ rfl
    change (etaleStalkMuPowIso_cup n hn s (tateTwistExponent n a)).inv ≫
        st.map (𝟙 _) ≫ (etaleStalkMuPowIso_cup n hn s (tateTwistExponent n a)).hom = 𝟙 _
    rw [st.map_id, Category.id_comp, Iso.inv_hom_id]
  have hL : (eSrc.hom ≫ st.map (((smallEtaleTateTwistModAddIso S n hn i j).hom ▷ Fk) ≫
        (smallEtaleTateTwistModAddIso S n hn (i + j) k).hom ≫
        eqToHom (congrArg (smallEtaleTateTwistMod S n) (add_assoc i j k))) ≫ eijkR.hom)
      ((moduleTensorPowerDiag z (tateTwistExponent n i) ⊗ₜ[Λ]
        moduleTensorPowerDiag z (tateTwistExponent n j)) ⊗ₜ[Λ]
        moduleTensorPowerDiag z (tateTwistExponent n k)) =
      moduleTensorPowerDiag z (tateTwistExponent n (i + (j + k))) := by
    have h1 : (((ei.inv ⊗ₘ ej.inv) ≫ Functor.LaxMonoidal.μ st Fi Fj ≫
          st.map (smallEtaleTateTwistModAddIso S n hn i j).hom ≫ eij.hom)
        (moduleTensorPowerDiag z (tateTwistExponent n i) ⊗ₜ[Λ]
          moduleTensorPowerDiag z (tateTwistExponent n j))) =
        moduleTensorPowerDiag z (tateTwistExponent n (i + j)) :=
      etaleStalk_smallEtaleTateTwistModAddIso_gen_cup n hn s ζ hζ₀ i j
    have h2 : (((eij.inv ⊗ₘ ek.inv) ≫ Functor.LaxMonoidal.μ st Fij Fk ≫
          st.map (smallEtaleTateTwistModAddIso S n hn (i + j) k).hom ≫ eijkL.hom)
        (moduleTensorPowerDiag z (tateTwistExponent n (i + j)) ⊗ₜ[Λ]
          moduleTensorPowerDiag z (tateTwistExponent n k))) =
        moduleTensorPowerDiag z (tateTwistExponent n ((i + j) + k)) :=
      etaleStalk_smallEtaleTateTwistModAddIso_gen_cup n hn s ζ hζ₀ (i + j) k
    have hstep : eSrc.hom ≫ st.map (((smallEtaleTateTwistModAddIso S n hn i j).hom ▷ Fk) ≫
          (smallEtaleTateTwistModAddIso S n hn (i + j) k).hom ≫
          eqToHom (congrArg (smallEtaleTateTwistMod S n) (add_assoc i j k))) ≫ eijkR.hom =
        ((((ei.inv ⊗ₘ ej.inv) ≫ Functor.LaxMonoidal.μ st Fi Fj ≫
          st.map (smallEtaleTateTwistModAddIso S n hn i j).hom ≫ eij.hom) ▷ _) ≫
          (((eij.inv ⊗ₘ ek.inv) ≫ Functor.LaxMonoidal.μ st Fij Fk ≫
            st.map (smallEtaleTateTwistModAddIso S n hn (i + j) k).hom ≫ eijkL.hom)) ≫
          (eijkL.inv ≫ st.map (eqToHom (congrArg (smallEtaleTateTwistMod S n) (add_assoc i j k))) ≫
            eijkR.hom)) := by
      dsimp only [eSrc, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom]
      simp only [Functor.map_comp, Category.assoc]
      rw [← Category.assoc (Functor.LaxMonoidal.μ st (Fi ⊗ Fj) Fk),
        ← Functor.LaxMonoidal.μ_natural_left]
      simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc,
        Category.id_comp, Category.comp_id, Iso.hom_inv_id, Iso.hom_inv_id_assoc]
      rfl
    rw [hstep, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ModuleCat.MonoidalCategory.whiskerRight_apply, h1, h2]
    have hc := ConcreteCategory.congr_hom (hcast (add_assoc i j k))
      (moduleTensorPowerDiag z (tateTwistExponent n (i + j + k)))
    refine hc.trans ?_
    have hdiag : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂),
        eqToHom (congrArg (moduleTensorPower M) hm) (moduleTensorPowerDiag z m₁) =
          moduleTensorPowerDiag z m₂ := by rintro m₁ _ rfl; rfl
    exact hdiag (congrArg (tateTwistExponent n) (add_assoc i j k))
  have hR : (eSrc.hom ≫ st.map ((α_ Fi Fj Fk).hom ≫
        (Fi ◁ (smallEtaleTateTwistModAddIso S n hn j k).hom) ≫
        (smallEtaleTateTwistModAddIso S n hn i (j + k)).hom) ≫ eijkR.hom)
      ((moduleTensorPowerDiag z (tateTwistExponent n i) ⊗ₜ[Λ]
        moduleTensorPowerDiag z (tateTwistExponent n j)) ⊗ₜ[Λ]
        moduleTensorPowerDiag z (tateTwistExponent n k)) =
      moduleTensorPowerDiag z (tateTwistExponent n (i + (j + k))) := by
    have h1 : (((ej.inv ⊗ₘ ek.inv) ≫ Functor.LaxMonoidal.μ st Fj Fk ≫
          st.map (smallEtaleTateTwistModAddIso S n hn j k).hom ≫ ejk.hom)
        (moduleTensorPowerDiag z (tateTwistExponent n j) ⊗ₜ[Λ]
          moduleTensorPowerDiag z (tateTwistExponent n k))) =
        moduleTensorPowerDiag z (tateTwistExponent n (j + k)) :=
      etaleStalk_smallEtaleTateTwistModAddIso_gen_cup n hn s ζ hζ₀ j k
    have h2 : (((ei.inv ⊗ₘ ejk.inv) ≫ Functor.LaxMonoidal.μ st Fi Fjk ≫
          st.map (smallEtaleTateTwistModAddIso S n hn i (j + k)).hom ≫ eijkR.hom)
        (moduleTensorPowerDiag z (tateTwistExponent n i) ⊗ₜ[Λ]
          moduleTensorPowerDiag z (tateTwistExponent n (j + k)))) =
        moduleTensorPowerDiag z (tateTwistExponent n (i + (j + k))) :=
      etaleStalk_smallEtaleTateTwistModAddIso_gen_cup n hn s ζ hζ₀ i (j + k)
    have hstep : eSrc.hom ≫ st.map ((α_ Fi Fj Fk).hom ≫
          (Fi ◁ (smallEtaleTateTwistModAddIso S n hn j k).hom) ≫
          (smallEtaleTateTwistModAddIso S n hn i (j + k)).hom) ≫ eijkR.hom =
        (α_ _ _ _).hom ≫
          (_ ◁ ((ej.inv ⊗ₘ ek.inv) ≫ Functor.LaxMonoidal.μ st Fj Fk ≫
            st.map (smallEtaleTateTwistModAddIso S n hn j k).hom ≫ ejk.hom)) ≫
          ((ei.inv ⊗ₘ ejk.inv) ≫ Functor.LaxMonoidal.μ st Fi Fjk ≫
            st.map (smallEtaleTateTwistModAddIso S n hn i (j + k)).hom ≫ eijkR.hom) := by
      dsimp only [eSrc, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom]
      simp only [Functor.map_comp, Category.assoc]
      have hassoc := Functor.LaxMonoidal.associativity st Fi Fj Fk
      have hsplit : ((ei.inv ⊗ₘ ej.inv) ≫ Functor.LaxMonoidal.μ st Fi Fj) ⊗ₘ ek.inv =
          ((ei.inv ⊗ₘ ej.inv) ⊗ₘ ek.inv) ≫ (Functor.LaxMonoidal.μ st Fi Fj ▷ st.obj Fk) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
      rw [hsplit, Category.assoc, reassoc_of% hassoc, ← Functor.LaxMonoidal.μ_natural_right_assoc]
      simp only [← id_tensorHom, associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
        Category.assoc, Category.id_comp, Category.comp_id, Iso.hom_inv_id]
      rfl
    rw [hstep, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply, h1, h2]
  have hgen : ∀ y : M, ∃ m : ℕ, m • z = y := fun y ↦ by
    let y' : Additive (rootsOfUnity n Ω) := y
    have hy : (y'.toMul.1 : Ω) ^ n = 1 :=
      (Units.val_pow_eq_pow_val y'.toMul.1 n).symm.trans <|
        congrArg Units.val ((mem_rootsOfUnity n y'.toMul.1).mp y'.toMul.2)
    obtain ⟨m, -, hm⟩ := hζ₀.eq_pow_of_pow_eq_one hy
    refine ⟨m, Additive.toMul.injective <| Subtype.ext <| Units.ext ?_⟩
    have hpow : Additive.toMul (m • Additive.ofMul ζ) = ζ ^ m :=
      (toMul_nsmul m (Additive.ofMul ζ)).trans (congrArg (· ^ m) (toMul_ofMul ζ))
    exact (congrArg (fun u : rootsOfUnity n Ω ↦ (u.1 : Ω)) hpow).trans
      (((congrArg Units.val (SubmonoidClass.coe_pow ζ m)).trans
        (Units.val_pow_eq_pow_val ζ.1 m)).trans hm)
  simp only [Category.assoc]; apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun ab c ↦ TensorProduct.inductionOn ab (fun a b ↦ ?_)
    (fun u v hu hv ↦ by rw [TensorProduct.add_tmul, map_add, map_add, hu, hv])
  obtain ⟨r₁, rfl⟩ := moduleTensorPower_eq_smul_diag_cup z hgen _ a
  obtain ⟨r₂, rfl⟩ := moduleTensorPower_eq_smul_diag_cup z hgen _ b
  obtain ⟨r₃, rfl⟩ := moduleTensorPower_eq_smul_diag_cup z hgen _ c
  change (eSrc.hom ≫ st.map _ ≫ eijkR.hom) _ = (eSrc.hom ≫ st.map _ ≫ eijkR.hom) _
  rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, map_smul, map_smul, hL, hR]

private lemma ext_cup_assoc_abstract {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [HasExt.{u} C] {Mi Mj Mk Mij Mjk Mijk : C}
    [PreservesFiniteLimits (tensorLeft Mi)] [PreservesFiniteColimits (tensorLeft Mi)]
    [(tensorLeft Mi).Additive]
    [PreservesFiniteLimits (tensorLeft Mj)] [PreservesFiniteColimits (tensorLeft Mj)]
    [(tensorLeft Mj).Additive]
    [PreservesFiniteLimits (tensorLeft Mij)] [PreservesFiniteColimits (tensorLeft Mij)]
    [(tensorLeft Mij).Additive]
    (m_ij : Mi ⊗ Mj ⟶ Mij) (m_jk : Mj ⊗ Mk ⟶ Mjk)
    (m_ij_k : Mij ⊗ Mk ⟶ Mijk) (m_i_jk : Mi ⊗ Mjk ⟶ Mijk)
    (hassoc : (m_ij ▷ Mk) ≫ m_ij_k = (α_ Mi Mj Mk).hom ≫ (Mi ◁ m_jk) ≫ m_i_jk)
    {p q r : ℕ} (a : Ext (𝟙_ C) Mi p) (b : Ext (𝟙_ C) Mj q) (c : Ext (𝟙_ C) Mk r) :
    eqToHom (congrArg (Ext (𝟙_ C) Mijk) (add_assoc p q r))
        ((a.comp (((Ext.mk₀ (ρ_ Mi).inv).comp (b.mapExactFunctor (tensorLeft Mi))
            (zero_add q)).comp (Ext.mk₀ m_ij) (add_zero q)) rfl).comp
          (((Ext.mk₀ (ρ_ Mij).inv).comp (c.mapExactFunctor (tensorLeft Mij)) (zero_add r)).comp
            (Ext.mk₀ m_ij_k) (add_zero r)) rfl) =
      a.comp (((Ext.mk₀ (ρ_ Mi).inv).comp
        ((b.comp (((Ext.mk₀ (ρ_ Mj).inv).comp (c.mapExactFunctor (tensorLeft Mj)) (zero_add r)).comp
          (Ext.mk₀ m_jk) (add_zero r)) rfl).mapExactFunctor (tensorLeft Mi))
            (zero_add (q + r))).comp
        (Ext.mk₀ m_i_jk) (add_zero (q + r))) rfl := by
  let σ : tensorLeft Mj ⋙ tensorLeft Mi ⟶ tensorLeft Mij :=
    { app G := (α_ Mi Mj G).inv ≫ (m_ij ▷ G)
      naturality {G₁ G₂} f := by
        dsimp only [Functor.comp_map, curriedTensor_obj_map]
        rw [associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange,
          Category.assoc] }
  have hnat_σ := Ext.mapExactFunctor_comp_mk₀_natTransApp c σ
  rw [Ext.comp_mapExactFunctor] at hnat_σ
  have hunit_σ : (Mi ◁ (ρ_ Mj).inv) ≫ σ.app (𝟙_ C) = m_ij ≫ (ρ_ Mij).inv := by
    dsimp only [σ]
    rw [← Category.assoc, ← rightUnitor_tensor_inv, rightUnitor_inv_naturality]
  have hadd_σ : σ.app Mk ≫ m_ij_k = (Mi ◁ m_jk) ≫ m_i_jk := by
    dsimp only [σ]; rw [Category.assoc, hassoc, Iso.inv_hom_id_assoc]
  let cMij := c.mapExactFunctor (tensorLeft Mij)
  let cMjMi := (c.mapExactFunctor (tensorLeft Mj)).mapExactFunctor (tensorLeft Mi)
  have hmid : (Ext.mk₀ m_ij).comp (((Ext.mk₀ (ρ_ Mij).inv).comp cMij (zero_add r)).comp
          (Ext.mk₀ m_ij_k) (add_zero r)) (zero_add r) =
      (((Ext.mk₀ (Mi ◁ (ρ_ Mj).inv)).comp cMjMi (zero_add r)).comp
        (Ext.mk₀ (Mi ◁ m_jk)) (add_zero r)).comp (Ext.mk₀ m_i_jk) (add_zero r) := by
    calc (Ext.mk₀ m_ij).comp (((Ext.mk₀ (ρ_ Mij).inv).comp cMij (zero_add r)).comp
            (Ext.mk₀ m_ij_k) (add_zero r)) (zero_add r)
        = ((Ext.mk₀ (m_ij ≫ (ρ_ Mij).inv)).comp cMij (zero_add r)).comp
            (Ext.mk₀ m_ij_k) (add_zero r) := by
          rw [← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ m_ij),
            ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ m_ij), Ext.mk₀_comp_mk₀]
      _ = ((Ext.mk₀ (Mi ◁ (ρ_ Mj).inv)).comp
            ((Ext.mk₀ (σ.app (𝟙_ C))).comp cMij (zero_add r)) (zero_add r)).comp
            (Ext.mk₀ m_ij_k) (add_zero r) := by
          rw [← hunit_σ, ← Ext.mk₀_comp_mk₀ (Mi ◁ (ρ_ Mj).inv),
            Ext.comp_assoc_of_second_deg_zero]
      _ = ((Ext.mk₀ (Mi ◁ (ρ_ Mj).inv)).comp
            (cMjMi.comp (Ext.mk₀ (σ.app Mk)) (add_zero r)) (zero_add r)).comp
            (Ext.mk₀ m_ij_k) (add_zero r) := by rw [← hnat_σ]
      _ = ((Ext.mk₀ (Mi ◁ (ρ_ Mj).inv)).comp cMjMi (zero_add r)).comp
            (Ext.mk₀ (σ.app Mk ≫ m_ij_k)) (add_zero r) := by
          rw [← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (Mi ◁ (ρ_ Mj).inv)) cMjMi
              (Ext.mk₀ (σ.app Mk)),
            Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (σ.app Mk)) (Ext.mk₀ m_ij_k),
            Ext.mk₀_comp_mk₀]
      _ = (((Ext.mk₀ (Mi ◁ (ρ_ Mj).inv)).comp cMjMi (zero_add r)).comp
            (Ext.mk₀ (Mi ◁ m_jk)) (add_zero r)).comp (Ext.mk₀ m_i_jk) (add_zero r) := by
          rw [hadd_σ, ← Ext.mk₀_comp_mk₀ (Mi ◁ m_jk),
            ← Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (Mi ◁ m_jk)) (Ext.mk₀ m_i_jk)]
  have hL_eq : (a.comp (((Ext.mk₀ (ρ_ Mi).inv).comp (b.mapExactFunctor (tensorLeft Mi))
          (zero_add q)).comp (Ext.mk₀ m_ij) (add_zero q)) rfl).comp
        (((Ext.mk₀ (ρ_ Mij).inv).comp cMij (zero_add r)).comp (Ext.mk₀ m_ij_k) (add_zero r)) rfl =
      a.comp (((Ext.mk₀ (ρ_ Mi).inv).comp
        ((b.comp (((Ext.mk₀ (ρ_ Mj).inv).comp (c.mapExactFunctor (tensorLeft Mj)) (zero_add r)).comp
          (Ext.mk₀ m_jk) (add_zero r)) rfl).mapExactFunctor (tensorLeft Mi))
            (zero_add (q + r))).comp
        (Ext.mk₀ m_i_jk) (add_zero (q + r))) (add_assoc p q r).symm := by
    rw [Ext.comp_assoc a _ _ rfl rfl rfl]
    congr 1
    rw [Ext.comp_assoc _ (Ext.mk₀ m_ij) _ (add_zero q) (zero_add r) (by rw [add_zero]), hmid]
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
    rw [Ext.comp_assoc (Ext.mk₀ (ρ_ Mi).inv) (b.mapExactFunctor (tensorLeft Mi)) _ (zero_add q) rfl
        (by rw [zero_add]),
      Ext.comp_assoc (Ext.mk₀ (ρ_ Mi).inv) _ (Ext.mk₀ m_i_jk) (zero_add (q + r)) (add_zero (q + r))
        (by rw [zero_add, add_zero]),
      Ext.comp_assoc (b.mapExactFunctor (tensorLeft Mi)) _ (Ext.mk₀ m_i_jk) rfl (add_zero r)
        (add_zero (q + r))]
    rfl
  rw [hL_eq]
  have hcast_comp : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (x : Ext (𝟙_ C) Mi p)
      (y : Ext Mi Mijk (q + r)) (h₁ : p + (q + r) = d₁),
      eqToHom (congrArg (Ext (𝟙_ C) Mijk) hd) (x.comp y h₁) = x.comp y (h₁.trans hd) := by
    rintro d₁ _ rfl x y h₁; rfl
  exact hcast_comp (add_assoc p q r) a _ (add_assoc p q r).symm

/-- **Associativity of the étale Tate-twist cup product**:
$(\alpha \smile \beta) \smile \gamma = \alpha \smile (\beta \smile \gamma)$ up to the canonical
twist and degree identifications. -/
theorem etaleTateCup_assoc (S : Scheme.{u}) (n : ℕ) [NeZero n] (hn : IsUnit (n : Γ(S, ⊤)))
    (i j k : ℤ) (p q r : ℕ) (α : (smallEtaleTateTwist S n i).H p)
    (β : (smallEtaleTateTwist S n j).H q) (γ : (smallEtaleTateTwist S n k).H r) :
    eqToHom (congrArg (smallEtaleTateTwist S n (i + (j + k))).H (add_assoc p q r))
        (Sheaf.H.map (eqToHom (by rw [add_assoc])) ((p + q) + r)
          (etaleTateCup S n hn (i + j) k (p + q) r (etaleTateCup S n hn i j p q α β) γ)) =
      etaleTateCup S n hn i (j + k) p (q + r) α (etaleTateCup S n hn j k q r β γ) := by
  let Λ := ZModLift.{u} n
  let Mi := smallEtaleTateTwistMod S n i; let Mj := smallEtaleTateTwistMod S n j
  let Mk := smallEtaleTateTwistMod S n k; let Mij := smallEtaleTateTwistMod S n (i + j)
  let Mjk := smallEtaleTateTwistMod S n (j + k)
  let MijkL := smallEtaleTateTwistMod S n ((i + j) + k)
  let MijkR := smallEtaleTateTwistMod S n (i + (j + k))
  let _ := preservesFiniteLimits_tensorLeft_tateTwist S n hn i
  let _ := preservesFiniteColimits_tensorLeft_tateTwist S n hn i
  let _ := preservesFiniteLimits_tensorLeft_tateTwist S n hn j
  let _ := preservesFiniteColimits_tensorLeft_tateTwist S n hn j
  let _ := preservesFiniteLimits_tensorLeft_tateTwist S n hn (i + j)
  let _ := preservesFiniteColimits_tensorLeft_tateTwist S n hn (i + j)
  let _ : (tensorLeft Mi).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _
    ((ObjectProperty.preservesFiniteLimits_iff _).mpr inferInstance)
  let _ : (tensorLeft Mj).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _
    ((ObjectProperty.preservesFiniteLimits_iff _).mpr inferInstance)
  let _ : (tensorLeft Mij).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _
    ((ObjectProperty.preservesFiniteLimits_iff _).mpr inferInstance)
  let a := (forgetModuleExtAddEquiv S Λ Mi p).symm α
  let b := (forgetModuleExtAddEquiv S Λ Mj q).symm β
  let c := (forgetModuleExtAddEquiv S Λ Mk r).symm γ
  let m_ij := (smallEtaleTateTwistModAddIso S n hn i j).hom
  let m_jk := (smallEtaleTateTwistModAddIso S n hn j k).hom
  let m_ij_k := (smallEtaleTateTwistModAddIso S n hn (i + j) k).hom
  let m_i_jk := (smallEtaleTateTwistModAddIso S n hn i (j + k)).hom
  let castM : MijkL ⟶ MijkR := eqToHom (congrArg (smallEtaleTateTwistMod S n) (add_assoc i j k))
  apply (forgetModuleExtAddEquiv S Λ MijkR (p + (q + r))).symm.injective
  have heq_deg : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (x : (smallEtaleTateTwist S n (i + (j + k))).H d₁),
      (forgetModuleExtAddEquiv S Λ MijkR d₂).symm
          (eqToHom (congrArg (smallEtaleTateTwist S n (i + (j + k))).H hd) x) =
        eqToHom (congrArg (Ext (𝟙_ _) MijkR) hd)
          ((forgetModuleExtAddEquiv S Λ MijkR d₁).symm x) := by
    rintro d₁ _ rfl x; rfl
  have heq_map : (forgetModuleExtAddEquiv S Λ MijkR ((p + q) + r)).symm
        (Sheaf.H.map (eqToHom (congrArg (smallEtaleTateTwist S n) (add_assoc i j k))) ((p + q) + r)
          (etaleTateCup S n hn (i + j) k (p + q) r (etaleTateCup S n hn i j p q α β) γ)) =
      ((forgetModuleExtAddEquiv S Λ MijkL ((p + q) + r)).symm
        (etaleTateCup S n hn (i + j) k (p + q) r (etaleTateCup S n hn i j p q α β) γ)).comp
        (Ext.mk₀ castM) (add_zero _) := by
    apply (forgetModuleExtAddEquiv S Λ MijkR ((p + q) + r)).injective
    have hL : (forgetModuleExtAddEquiv S Λ MijkR ((p + q) + r))
          ((forgetModuleExtAddEquiv S Λ MijkR ((p + q) + r)).symm
            (Sheaf.H.map (eqToHom (congrArg (smallEtaleTateTwist S n) (add_assoc i j k)))
              ((p + q) + r)
              (etaleTateCup S n hn (i + j) k (p + q) r
                (etaleTateCup S n hn i j p q α β) γ))) =
        Sheaf.H.map (eqToHom (congrArg (smallEtaleTateTwist S n) (add_assoc i j k)))
          ((p + q) + r)
          (etaleTateCup S n hn (i + j) k (p + q) r (etaleTateCup S n hn i j p q α β) γ) :=
      (forgetModuleExtAddEquiv S Λ MijkR ((p + q) + r)).apply_symm_apply _
    have hR : (forgetModuleExtAddEquiv S Λ MijkL ((p + q) + r))
          ((forgetModuleExtAddEquiv S Λ MijkL ((p + q) + r)).symm
            (etaleTateCup S n hn (i + j) k (p + q) r (etaleTateCup S n hn i j p q α β) γ)) =
        etaleTateCup S n hn (i + j) k (p + q) r (etaleTateCup S n hn i j p q α β) γ :=
      (forgetModuleExtAddEquiv S Λ MijkL ((p + q) + r)).apply_symm_apply _
    have hc : (forgetModSheaf S Λ).map castM =
        eqToHom (congrArg (smallEtaleTateTwist S n) (add_assoc i j k)) :=
      eqToHom_map (forgetModSheaf S Λ) (congrArg (smallEtaleTateTwistMod S n) (add_assoc i j k))
    rw [hL, forgetModuleExtAddEquiv_comp_mk₀, hR, hc]; rfl
  rw [heq_deg (add_assoc p q r), heq_map, etaleTateCup_eq, etaleTateCup_eq, etaleTateCup_eq,
    etaleTateCup_eq]
  have hfold : (((a.comp (((Ext.mk₀ (ρ_ Mi).inv).comp (b.mapExactFunctor (tensorLeft Mi))
          (zero_add q)).comp (Ext.mk₀ m_ij) (add_zero q)) rfl).comp
        (((Ext.mk₀ (ρ_ Mij).inv).comp (c.mapExactFunctor (tensorLeft Mij)) (zero_add r)).comp
          (Ext.mk₀ m_ij_k) (add_zero r)) rfl).comp (Ext.mk₀ castM) (add_zero _)) =
      (a.comp (((Ext.mk₀ (ρ_ Mi).inv).comp (b.mapExactFunctor (tensorLeft Mi))
          (zero_add q)).comp (Ext.mk₀ m_ij) (add_zero q)) rfl).comp
        (((Ext.mk₀ (ρ_ Mij).inv).comp (c.mapExactFunctor (tensorLeft Mij)) (zero_add r)).comp
          (Ext.mk₀ (m_ij_k ≫ castM)) (add_zero r)) rfl := by
    rw [Ext.comp_assoc_of_third_deg_zero _ _ (Ext.mk₀ castM),
      Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ m_ij_k) (Ext.mk₀ castM), Ext.mk₀_comp_mk₀]
  change eqToHom (congrArg (Ext (𝟙_ _) MijkR) (add_assoc p q r)) _ = _
  rw [hfold]
  exact ext_cup_assoc_abstract m_ij m_jk (m_ij_k ≫ castM) m_i_jk
    (smallEtaleTateTwistModAddIso_assoc n hn i j k) a b c

end TateCupAssociativity

/-! ### 2. Universal Laurent Root-of-Unity Invariance and Punctured Open Restriction -/
section LaurentRootsAndOpenRestrict

private lemma laurent_coeff_one {R : Type u} [CommRing R] (m : ℤ) :
    (1 : R[T;T⁻¹]).coeff m = if m = 0 then 1 else 0 := by
  rw [← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply]

private lemma laurent_coeff_C_mul_T {R : Type u} [CommRing R] (r : R) (k m : ℤ) :
    (LaurentPolynomial.C r * LaurentPolynomial.T k).coeff m = if k = m then r else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_apply

private lemma laurent_coeff_C_mul {R : Type u} [CommRing R] (r : R) (p : R[T;T⁻¹]) (m : ℤ) :
    (LaurentPolynomial.C r * p).coeff m = r * p.coeff m := by
  rw [← LaurentPolynomial.smul_eq_C_mul]; rfl

private lemma laurent_coeff_sub {R : Type u} [CommRing R] (p q : R[T;T⁻¹]) (m : ℤ) :
    (p - q).coeff m = p.coeff m - q.coeff m := rfl

private lemma laurent_coeff_sum {R : Type u} [CommRing R] {ι : Type*} (s : Finset ι)
    (g : ι → R[T;T⁻¹]) (m : ℤ) : (∑ k ∈ s, g k).coeff m = ∑ k ∈ s, (g k).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

private lemma laurent_isUnit_of_isDomain {D : Type u} [CommRing D] [IsDomain D]
    {f : D[T;T⁻¹]} (hf : IsUnit f) : ∃ (c : Dˣ) (k : ℤ), f = LaurentPolynomial.C (c : D) *
      LaurentPolynomial.T k := by
  classical
  obtain ⟨g, hfg⟩ := hf.exists_right_inv
  have hf0 : f ≠ 0 := hf.ne_zero
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hfg
  have hfs : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h ↦
    hf0 (LaurentPolynomial.ext fun m ↦ by simpa using congrFun (congrArg DFunLike.coe h) m)
  have hgs : g.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h ↦
    hg0 (LaurentPolynomial.ext fun m ↦ by simpa using congrFun (congrArg DFunLike.coe h) m)
  let Mf := f.coeff.support.max' hfs; let mf := f.coeff.support.min' hfs
  let Mg := g.coeff.support.max' hgs; let mg := g.coeff.support.min' hgs
  have hmax : (f * g).coeff (Mf + Mg) = f.coeff Mf * g.coeff Mg := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single Mf]
    · rw [Finsupp.sum, Finset.sum_eq_single Mg]
      · simp
      · intro b _ hne; split_ifs with h
        · exact absurd (add_left_cancel h) hne
        · rfl
      · intro h; exact absurd (Finset.max'_mem _ hgs) h
    · intro a ha hne; rw [Finsupp.sum]; refine Finset.sum_eq_zero fun b hb ↦ ?_
      split_ifs with h
      · have h1 : a ≤ Mf := Finset.le_max' _ a ha
        have h2 : b ≤ Mg := Finset.le_max' _ b hb
        exact absurd (by omega) hne
      · rfl
    · intro h; exact absurd (Finset.max'_mem _ hfs) h
  have hmin : (f * g).coeff (mf + mg) = f.coeff mf * g.coeff mg := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single mf]
    · rw [Finsupp.sum, Finset.sum_eq_single mg]
      · simp
      · intro b _ hne; split_ifs with h
        · exact absurd (add_left_cancel h) hne
        · rfl
      · intro h; exact absurd (Finset.min'_mem _ hgs) h
    · intro a ha hne; rw [Finsupp.sum]; refine Finset.sum_eq_zero fun b hb ↦ ?_
      split_ifs with h
      · have h1 : mf ≤ a := Finset.min'_le _ a ha
        have h2 : mg ≤ b := Finset.min'_le _ b hb
        exact absurd (by omega) hne
      · rfl
    · intro h; exact absurd (Finset.min'_mem _ hfs) h
  have hmax_ne : (1 : D[T;T⁻¹]).coeff (Mf + Mg) ≠ 0 := by
    rw [← hfg, hmax]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hfs))
      (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hgs))
  have hmin_ne : (1 : D[T;T⁻¹]).coeff (mf + mg) ≠ 0 := by
    rw [← hfg, hmin]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hfs))
      (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hgs))
  have hM0 : Mf + Mg = 0 := by
    by_contra h
    exact hmax_ne (by rw [laurent_coeff_one]; simp only [h, ↓reduceIte])
  have hm0 : mf + mg = 0 := by
    by_contra h
    exact hmin_ne (by rw [laurent_coeff_one]; simp only [h, ↓reduceIte])
  have hle_f : mf ≤ Mf := Finset.min'_le _ Mf (Finset.max'_mem _ hfs)
  have hle_g : mg ≤ Mg := Finset.min'_le _ Mg (Finset.max'_mem _ hgs)
  have hfeq : mf = Mf := by omega
  have hc_mul : f.coeff Mf * g.coeff Mg = 1 := by
    rw [← hmax, hfg, hM0, laurent_coeff_one]; simp only [↓reduceIte]
  refine ⟨Units.mkOfMulEqOne (f.coeff Mf) (g.coeff Mg) hc_mul, Mf, ?_⟩
  refine LaurentPolynomial.ext fun m ↦ ?_
  by_cases hm : m = Mf
  · subst hm; rw [laurent_coeff_C_mul_T]; simp only [↓reduceIte]; rfl
  · have hnot : m ∉ f.coeff.support := fun hmem ↦
      hm (le_antisymm (Finset.le_max' _ m hmem) (hfeq ▸ Finset.min'_le _ m hmem))
    rw [Finsupp.notMem_support_iff.mp hnot, laurent_coeff_C_mul_T]
    simp only [Ne.symm hm, ↓reduceIte]

/-- **Universal root-of-unity invariance for Laurent polynomials**: for every commutative ring $B$
with $n \in B^\times$, the inclusion $B \to B[T, T^{-1}]$ induces a bijection
$\mu_n(B) \xrightarrow{\sim} \mu_n(B[T, T^{-1}])$. -/
theorem bijective_restrictRootsOfUnity_laurent (B : Type u) [CommRing B] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : B)) :
    Function.Bijective (restrictRootsOfUnity (LaurentPolynomial.C : B →+* B[T;T⁻¹]) n) := by
  classical
  rcases subsingleton_or_nontrivial B with hsub | hnt
  · have : Subsingleton B[T;T⁻¹] :=
      ⟨fun p q ↦ LaurentPolynomial.ext fun _ ↦ Subsingleton.elim _ _⟩
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun w ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  have hCinj : Function.Injective (LaurentPolynomial.C : B →+* B[T;T⁻¹]) := fun a b h ↦ by
    have h0 := congrArg (fun p : B[T;T⁻¹] ↦ p.coeff 0) h
    simpa only [LaurentPolynomial.C_apply, ite_true] using h0
  refine ⟨fun u₁ u₂ hu ↦ Subtype.ext (Units.ext (hCinj (by
    simpa [restrictRootsOfUnity] using congrArg (fun z : rootsOfUnity n B[T;T⁻¹] ↦ (z.1 : B[T;T⁻¹]))
      hu))), fun u ↦ ?_⟩
  let f : B[T;T⁻¹] := u.1
  have hfn : f ^ n = 1 := (mem_rootsOfUnity' n u.1).mp u.2
  have hnil : ∀ m : ℤ, m ≠ 0 → IsNilpotent (f.coeff m) := fun m hm ↦ by
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    rintro P hP; have : P.IsPrime := hP
    let q := AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk P)
    have hq_unit : IsUnit (q f) := u.1.isUnit.map q
    obtain ⟨c, k, hck⟩ := laurent_isUnit_of_isDomain hq_unit
    have hqn : (q f) ^ n = 1 := by rw [← map_pow, hfn, map_one]
    have hnk : (n : ℤ) * k = 0 := by
      have h1 : (LaurentPolynomial.C (c : B ⧸ P) * LaurentPolynomial.T k) ^ n =
          LaurentPolynomial.C ((c : B ⧸ P) ^ n) * LaurentPolynomial.T ((n : ℤ) * k) := by
        rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow]
      rw [hck, h1] at hqn
      have h0 := congrArg (fun p : (B ⧸ P)[T;T⁻¹] ↦ p.coeff ((n : ℤ) * k)) hqn
      have hne : ((c : B ⧸ P) ^ n) ≠ 0 := pow_ne_zero n c.ne_zero
      by_contra hnk0
      rw [laurent_coeff_C_mul_T, laurent_coeff_one] at h0
      simp only [↓reduceIte, hnk0] at h0
      exact hne h0
    have hk0 : k = 0 := (mul_eq_zero.mp hnk).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne n))
    have hcm : (q f).coeff m = 0 := by
      rw [hck, hk0, laurent_coeff_C_mul_T]; simp only [Ne.symm hm, ↓reduceIte]
    have hqcoeff : (q f).coeff m = Ideal.Quotient.mk P (f.coeff m) := by
      simp [q, AddMonoidAlgebra.coeff_mapRingHom]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hqcoeff.symm.trans hcm)
  have hc_unit : IsUnit (f.coeff 0) := by
    by_contra hnu
    obtain ⟨M, hMm, hM⟩ := Ideal.exists_le_maximal (Ideal.span {f.coeff 0})
      (Ideal.span_singleton_ne_top hnu)
    have hcM : f.coeff 0 ∈ M := hM (Ideal.subset_span rfl)
    let q := AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk M)
    have hqf0 : q f = 0 := LaurentPolynomial.ext fun m ↦ by
      have hqc : (q f).coeff m = Ideal.Quotient.mk M (f.coeff m) := by
        simp [q, AddMonoidAlgebra.coeff_mapRingHom]
      rw [hqc, show (0 : (B ⧸ M)[T;T⁻¹]).coeff m = 0 from rfl, Ideal.Quotient.eq_zero_iff_mem]
      by_cases hm : m = 0
      · subst hm; exact hcM
      · have := hnil m hm
        rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf] at this
        exact this hMm.isPrime
    have h01 : (0 : (B ⧸ M)[T;T⁻¹]) = 1 := by
      rw [← zero_pow (NeZero.ne n), ← hqf0, ← map_pow, hfn, map_one]
    have h1M : (1 : B) ∈ M := by
      have h0 := congrArg (fun p : (B ⧸ M)[T;T⁻¹] ↦ p.coeff 0) h01
      rw [laurent_coeff_one] at h0; simp only [↓reduceIte] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_one]; exact h0.symm)
    exact hMm.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
  let J : Ideal B := Ideal.span ((f.coeff.support.erase 0).image f.coeff : Set B)
  have hJ_nil : ∃ N : ℕ, J ^ N = ⊥ := by
    have hstep : ∀ s : Finset B, (∀ x ∈ s, IsNilpotent x) →
        ∃ N : ℕ, (Ideal.span (s : Set B)) ^ N = ⊥ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨1, by simp⟩
      | insert a s ha ih =>
        intro hall
        obtain ⟨k, hk⟩ := hall a (Finset.mem_insert_self a s)
        obtain ⟨m, hm⟩ := ih fun x hx ↦ hall x (Finset.mem_insert_of_mem hx)
        refine ⟨k + m, eq_bot_iff.mpr ?_⟩
        rw [Finset.coe_insert, Ideal.span_insert]
        refine (Ideal.sup_pow_add_le_pow_sup_pow (I := Ideal.span {a})
          (J := Ideal.span (s : Set B))).trans ?_
        rw [Ideal.span_singleton_pow, hk, Ideal.span_singleton_eq_bot.mpr rfl, hm, bot_sup_eq]
    exact hstep _ fun x hx ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      exact hnil m (Finset.mem_erase.mp hm).1
  let c := f.coeff 0; let η : B[T;T⁻¹] := f - LaurentPolynomial.C c
  have hη_mem : ∀ m : ℤ, η.coeff m ∈ J := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; rw [laurent_coeff_sub, LaurentPolynomial.C_apply]
      simp only [↓reduceIte, c, sub_self]; exact J.zero_mem
    · by_cases hs : m ∈ f.coeff.support
      · have hηm : η.coeff m = f.coeff m := by
          rw [laurent_coeff_sub, LaurentPolynomial.C_apply]; simp only [hm, ↓reduceIte, sub_zero]
        rw [hηm]
        exact Ideal.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hm, hs⟩)))
      · have hηm : η.coeff m = 0 := by
          rw [laurent_coeff_sub, LaurentPolynomial.C_apply]
          simp only [hm, ↓reduceIte, sub_zero, Finsupp.notMem_support_iff.mp hs]
        rw [hηm]; exact J.zero_mem
  have hη_pow : ∀ r : ℕ, ∀ m : ℤ, (η ^ (r + 2)).coeff m ∈ J ^ 2 := fun r ↦ by
    induction r with
    | zero =>
      intro m; rw [Nat.zero_add, pow_two η, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      refine Ideal.sum_mem _ fun a _ ↦ ?_
      rw [Finsupp.sum]; refine Ideal.sum_mem _ fun b _ ↦ ?_
      split_ifs
      · rw [pow_two]; exact Ideal.mul_mem_mul (hη_mem a) (hη_mem b)
      · exact (J ^ 2).zero_mem
    | succ r ih =>
      intro m; rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ η, AddMonoidAlgebra.coeff_mul,
        Finsupp.sum]
      refine Ideal.sum_mem _ fun a _ ↦ ?_
      rw [Finsupp.sum]; refine Ideal.sum_mem _ fun b _ ↦ ?_
      split_ifs
      · exact (J ^ 2).mul_mem_right _ (ih a)
      · exact (J ^ 2).zero_mem
  have hJ_le : J ≤ J ^ 2 := by
    rw [Ideal.span_le]; intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hpow := congrArg (fun p : B[T;T⁻¹] ↦ p.coeff m) ((show LaurentPolynomial.C c + η = f from
      add_sub_cancel _ _) ▸ hfn)
    rw [add_pow, laurent_coeff_one, laurent_coeff_sum] at hpow; simp only [hm0, ↓reduceIte] at hpow
    have htail_mem : ∀ k ∈ Finset.range (n + 1), k ≠ n - 1 →
        ((LaurentPolynomial.C c) ^ k * η ^ (n - k) * (n.choose k : B[T;T⁻¹])).coeff m ∈ J ^ 2 := by
      intro k hk hkne
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkeq : k = n
      · subst hkeq; rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
          ← map_pow, LaurentPolynomial.C_apply]; simp only [hm0, ↓reduceIte]
        exact (J ^ 2).zero_mem
      · obtain ⟨r, hr⟩ : ∃ r, n - k = r + 2 := ⟨n - k - 2, by omega⟩
        rw [hr, ← map_pow, show (n.choose k : B[T;T⁻¹]) = LaurentPolynomial.C (n.choose k : B) by
          simp, mul_right_comm, ← map_mul, laurent_coeff_C_mul]
        exact (J ^ 2).mul_mem_left _ (hη_pow r m)
    have hmem_one : ((LaurentPolynomial.C c) ^ (n - 1) * η ^ (n - (n - 1)) *
        (n.choose (n - 1) : B[T;T⁻¹])).coeff m ∈ J ^ 2 := by
      have hn1_mem : n - 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hsplit := Finset.add_sum_erase (Finset.range (n + 1))
        (fun k ↦ ((LaurentPolynomial.C c) ^ k * η ^ (n - k) * (n.choose k : B[T;T⁻¹])).coeff m)
        hn1_mem
      rw [hpow] at hsplit
      have hrest : ∑ k ∈ (Finset.range (n + 1)).erase (n - 1),
          ((LaurentPolynomial.C c) ^ k * η ^ (n - k) * (n.choose k : B[T;T⁻¹])).coeff m ∈ J ^ 2 :=
        Ideal.sum_mem _ fun k hk ↦
          htail_mem k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
      have hneg := (J ^ 2).neg_mem hrest
      rwa [show -∑ k ∈ (Finset.range (n + 1)).erase (n - 1),
          ((LaurentPolynomial.C c) ^ k * η ^ (n - k) * (n.choose k : B[T;T⁻¹])).coeff m =
          ((LaurentPolynomial.C c) ^ (n - 1) * η ^ (n - (n - 1)) *
            (n.choose (n - 1) : B[T;T⁻¹])).coeff m by
        exact (eq_neg_of_add_eq_zero_left hsplit).symm] at hneg
    have hcoeff_one : ((LaurentPolynomial.C c) ^ (n - 1) * η ^ (n - (n - 1)) *
        (n.choose (n - 1) : B[T;T⁻¹])).coeff m = (c ^ (n - 1) * (n : B)) * f.coeff m := by
      have hsub1 : n - (n - 1) = 1 := by have := NeZero.pos n; omega
      have hch : n.choose (n - 1) = n := by
        rw [← Nat.choose_symm (Nat.sub_le n 1), hsub1, Nat.choose_one_right]
      have hηm : η.coeff m = f.coeff m := by
        rw [laurent_coeff_sub, LaurentPolynomial.C_apply]; simp only [hm0, ↓reduceIte, sub_zero]
      rw [hsub1, pow_one, hch, ← map_pow, show (n : B[T;T⁻¹]) = LaurentPolynomial.C (n : B) by simp,
        mul_right_comm, ← map_mul, laurent_coeff_C_mul, hηm]
    rw [hcoeff_one] at hmem_one
    have hu_fac : IsUnit (c ^ (n - 1) * (n : B)) := (hc_unit.pow (n - 1)).mul hn
    have hmul := (J ^ 2).mul_mem_left (hu_fac.unit⁻¹ : Bˣ) hmem_one
    rwa [← mul_assoc, IsUnit.val_inv_mul, one_mul] at hmul
  have hJ_bot : J = ⊥ := by
    obtain ⟨N, hN⟩ := hJ_nil
    have hpow_le : ∀ t : ℕ, J ≤ J ^ (t + 1) := fun t ↦ by
      induction t with
      | zero => rw [pow_one]
      | succ t ih =>
        refine ih.trans ?_
        rw [pow_succ _ t]
        refine (Ideal.mul_mono_right hJ_le).trans ?_
        rw [pow_two, ← mul_assoc, ← pow_succ, ← pow_succ]
    rcases N with _ | N
    · rw [pow_zero, Ideal.one_eq_top] at hN; exact eq_bot_iff.mpr (le_top.trans hN.le)
    · exact eq_bot_iff.mpr ((hpow_le N).trans hN.le)
  have hf_eq : f = LaurentPolynomial.C c := by
    refine LaurentPolynomial.ext fun m ↦ ?_
    by_cases hm : m = 0
    · subst hm; rw [LaurentPolynomial.C_apply]; simp only [↓reduceIte]; rfl
    · have hη0 : η.coeff m = 0 := Ideal.mem_bot.mp (hJ_bot ▸ hη_mem m)
      have hηm : η.coeff m = f.coeff m := by
        rw [laurent_coeff_sub, LaurentPolynomial.C_apply]; simp only [hm, ↓reduceIte, sub_zero]
      rw [← hηm, hη0, LaurentPolynomial.C_apply]; simp only [hm, ↓reduceIte]
  have hcn : hc_unit.unit ^ n = 1 := Units.ext <| hCinj <| by
    rw [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one, IsUnit.unit_spec, ← hf_eq, hfn]
  refine ⟨⟨hc_unit.unit, (mem_rootsOfUnity' n hc_unit.unit).mpr (by
    rw [← Units.val_pow_eq_pow_val, hcn]; rfl)⟩, Subtype.ext (Units.ext ?_)⟩
  simpa [restrictRootsOfUnity] using hf_eq.symm

/-- For every commutative ring $B$ with $n \in B^\times$, the localization map
$B[X] \to B[X]_X$ induces a bijection $\mu_n(B[X]) \xrightarrow{\sim} \mu_n(B[X]_X)$. -/
theorem bijective_restrictRootsOfUnity_poly_to_awayX (B : Type u) [CommRing B] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : B)) :
    Function.Bijective (restrictRootsOfUnity
      (algebraMap B[X] (Localization.Away (Polynomial.X : B[X]))) n) := by
  let eL := laurentEquivLocalizationAway B
  have hC : (algebraMap B[X] (Localization.Away (Polynomial.X : B[X]))).comp Polynomial.C =
      eL.toRingHom.comp LaurentPolynomial.C := by
    ext b
    change algebraMap B[X] (Localization.Away (Polynomial.X : B[X])) (Polynomial.C b) =
      eL (LaurentPolynomial.C b)
    rw [← Polynomial.toLaurent_C b]
    exact (IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : B[X])) B[T;T⁻¹]
      (Localization.Away (Polynomial.X : B[X])) |>.commutes (Polynomial.C b)).symm
  have hbijC : Function.Bijective (restrictRootsOfUnity
      ((algebraMap B[X] (Localization.Away (Polynomial.X : B[X]))).comp Polynomial.C) n) := by
    rw [hC]
    have hcomp : restrictRootsOfUnity (eL.toRingHom.comp LaurentPolynomial.C) n =
        (restrictRootsOfUnity eL.toRingHom n).comp
          (restrictRootsOfUnity LaurentPolynomial.C n) := by
      ext u; rfl
    rw [hcomp]
    have heL : Function.Bijective (restrictRootsOfUnity eL.toRingHom n) :=
      ⟨fun u₁ u₂ h ↦ Subtype.ext (Units.ext (eL.injective (by
          have hv := congrArg (fun z : rootsOfUnity n (Localization.Away (Polynomial.X : B[X])) ↦
            ((z.1 : (Localization.Away (Polynomial.X : B[X]))ˣ) :
              Localization.Away (Polynomial.X : B[X]))) h
          simpa [restrictRootsOfUnity] using hv))),
        fun w ↦ ⟨restrictRootsOfUnity eL.symm.toRingHom n w, Subtype.ext (Units.ext (by
          simp [restrictRootsOfUnity]))⟩⟩
    exact heL.comp (bijective_restrictRootsOfUnity_laurent B n hn)
  have hinj : Function.Injective (restrictRootsOfUnity
      (algebraMap B[X] (Localization.Away (Polynomial.X : B[X]))) n) := fun u₁ u₂ hu ↦ by
    apply Subtype.ext; apply Units.ext
    have hloc : algebraMap B[X] (Localization.Away (Polynomial.X : B[X])) (u₁.1 : B[X]) =
        algebraMap B[X] (Localization.Away (Polynomial.X : B[X])) (u₂.1 : B[X]) := by
      have hv := congrArg (fun w : rootsOfUnity n (Localization.Away (Polynomial.X : B[X])) ↦
        ((w.1 : (Localization.Away (Polynomial.X : B[X]))ˣ) :
          Localization.Away (Polynomial.X : B[X]))) hu
      simpa [restrictRootsOfUnity] using hv
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers
      (Polynomial.X : B[X])) _).mp hloc
    ext j
    have hcj := congrArg (fun f : B[X] ↦ f.coeff (j + m)) hm
    rwa [mul_comm (Polynomial.X ^ m), mul_comm (Polynomial.X ^ m),
      Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_X_pow] at hcj
  exact ⟨hinj, fun w ↦ let ⟨a, ha⟩ := hbijC.2 w; ⟨restrictRootsOfUnity Polynomial.C n a, ha⟩⟩

/-- **Punctured open-restriction isomorphism**: for any ring $R$, $d \ge 0$, and $n \in R^\times$,
the restriction $\pi_{p,*} \mu_n \to (\pi_p \circ j_W)_* j_W^* \mu_n$ is an isomorphism in
$\mathbf{Sh}((\mathbb{P}^{d-1}_R)_{\mathrm{ét}}, \mathrm{Mod}_{\mathbb{Z}/n\mathbb{Z}})$. -/
theorem isIso_openRestrict_projSpacePunctured (R : Type u) [CommRing R] (d n : ℕ) [NeZero n]
    (hn : IsUnit (n : R)) :
    IsIso ((smallEtaleOpenRestrictNatTrans
        (projSpacePuncturedExcisionSquare R d).openComplPullback.ι
        (projSpacePuncturedProj R d) (ZModLift.{u} n)).app
      (smallEtaleTateTwistMod (projSpacePuncturedOpen R d).toScheme n 1)) := by
  let H := projSpaceScheme R d; let W := (projSpacePuncturedOpen R d).toScheme
  let D := projSpacePuncturedExcisionSquare R d
  let jW : D.openComplPullback.toScheme ⟶ W := D.openComplPullback.ι
  let πp := projSpacePuncturedProj R d; let Λ := ZModLift.{u} n
  let ρ := smallEtaleOpenRestrictNatTrans (X := W) jW πp Λ
  have hNat1 := ρ.naturality (smallEtaleTateTwistModOneIso W n).hom
  suffices hMu : IsIso (ρ.app (smallEtaleMuMod W n)) by
    have _ : IsIso (ρ.app (smallEtaleMuMod W n)) := hMu
    let g1 := (jW.smallEtalePullback (ModuleCat.{u} Λ) ⋙
      (jW ≫ πp).smallEtalePushforward (ModuleCat.{u} Λ)).map
        (smallEtaleTateTwistModOneIso W n).hom
    have _ : IsIso (ρ.app (smallEtaleTateTwistMod W n 1) ≫ g1) := by
      rw [← hNat1]; infer_instance
    exact IsIso.of_isIso_comp_right (ρ.app (smallEtaleTateTwistMod W n 1)) g1
  let μW := smallEtaleMuMod W n; let μWo := smallEtaleMuMod D.openComplPullback.toScheme n
  have hnW : IsUnit (n : Γ(W, ⊤)) :=
    isUnit_natCast_of_hom ((projSpacePuncturedOpen R d).ι ≫ projSpaceToSpec R (d + 1))
      (by simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (.of R)).inv.hom)
  let eJ : (jW.smallEtalePullback (ModuleCat.{u} Λ)).obj μW ≅ μWo :=
    smallEtaleMuModPullbackIso jW n hnW
  let φ' : (πp.smallEtalePushforward (ModuleCat.{u} Λ)).obj μW ⟶
      (πp.smallEtalePushforward (ModuleCat.{u} Λ)).obj
        ((jW.smallEtalePushforward (ModuleCat.{u} Λ)).obj μWo) :=
    (πp.smallEtalePushforward (ModuleCat.{u} Λ)).map (smallEtaleMuModPushforwardHom jW n)
  have hφeq : ρ.app μW ≫ ((jW ≫ πp).smallEtalePushforward (ModuleCat.{u} Λ)).map eJ.hom =
      φ' ≫ (smallEtalePushforwardCompIso jW πp (ModuleCat.{u} Λ)).hom.app μWo := by
    let adjJ := jW.smallEtaleAdjunction (ModuleCat.{u} Λ)
    have hmu : adjJ.unit.app μW ≫ (jW.smallEtalePushforward (ModuleCat.{u} Λ)).map eJ.hom =
        smallEtaleMuModPushforwardHom jW n := by
      rw [← adjJ.homEquiv_unit μW μWo eJ.hom, smallEtaleMuModPullbackIso_hom jW n hnW]
      exact Equiv.apply_symm_apply _ _
    have hnatC := (smallEtalePushforwardCompIso jW πp (ModuleCat.{u} Λ)).hom.naturality eJ.hom
    dsimp only [Functor.comp_map] at hnatC
    have hρ_def : ρ.app μW = (πp.smallEtalePushforward (ModuleCat.{u} Λ)).map (adjJ.unit.app μW) ≫
        (smallEtalePushforwardCompIso jW πp (ModuleCat.{u} Λ)).hom.app _ := rfl
    rw [hρ_def, Category.assoc, ← hnatC, ← Category.assoc,
      ← (πp.smallEtalePushforward (ModuleCat.{u} Λ)).map_comp, hmu]
  suffices hφ' : IsIso φ' by
    have _ : IsIso (ρ.app μW ≫ ((jW ≫ πp).smallEtalePushforward (ModuleCat.{u} Λ)).map eJ.hom) :=
      hφeq.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right (ρ.app μW)
      (((jW ≫ πp).smallEtalePushforward (ModuleCat.{u} Λ)).map eJ.hom)
  have hbij_chart (k : Fin d) (B : Type u) [CommRing B]
      (ψ : Away (projSpaceGrading R d) (projSpaceCoord R d k) →+* B)
      (hEt : Etale (Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (projSpaceGrading R d) (projSpaceCoord R d k)
          (projSpaceCoord_mem R d k) one_pos)) :
      let V : H.Etale := @Scheme.Etale.mk _ _ (Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (projSpaceGrading R d) (projSpaceCoord R d k)
          (projSpaceCoord_mem R d k) one_pos) hEt
      Function.Bijective (φ'.hom.app (op V)) := by
    intro V
    let jLoc : Spec (.of (Localization.Away (Polynomial.X : B[X]))) ⟶ Spec (.of B[X]) :=
      Spec.map (CommRingCat.ofHom (algebraMap B[X] (Localization.Away (Polynomial.X : B[X]))))
    let e0 : (πp.smallEtaleBaseChange.obj V).left ≅ pullback V.hom πp :=
      Comma.leftIso (πp.smallEtaleBaseChangeCompForgetIso.app V)
    have he0_w : e0.hom ≫ pullback.snd V.hom πp = (πp.smallEtaleBaseChange.obj V).hom :=
      Over.w (πp.smallEtaleBaseChangeCompForgetIso.app V).hom
    have he0_inv_w : e0.inv ≫ (πp.smallEtaleBaseChange.obj V).hom = pullback.snd V.hom πp := by
      rw [← he0_w, Iso.inv_hom_id_assoc]
    let ePoly : (πp.smallEtaleBaseChange.obj V).left ≅ Spec (.of B[X]) :=
      e0 ≪≫ pullbackSymmetry V.hom πp ≪≫ projSpacePuncturedProjPullbackIsoSpecPoly R B d k ψ
    let e1 : (jW.smallEtaleBaseChange.obj (πp.smallEtaleBaseChange.obj V)).left ≅
        pullback (πp.smallEtaleBaseChange.obj V).hom jW :=
      Comma.leftIso (jW.smallEtaleBaseChangeCompForgetIso.app (πp.smallEtaleBaseChange.obj V))
    let ePB2 : pullback (πp.smallEtaleBaseChange.obj V).hom jW ≅ pullback (jW ≫ πp) V.hom :=
      { hom := pullback.lift (pullback.snd _ jW)
          (pullback.fst _ jW ≫ e0.hom ≫ pullback.fst V.hom πp) (by
            simp only [Category.assoc]
            rw [pullback.condition, ← Category.assoc e0.hom, he0_w, pullback.condition_assoc])
        inv := pullback.lift
          (pullback.lift (pullback.snd (jW ≫ πp) V.hom) (pullback.fst (jW ≫ πp) V.hom ≫ jW)
              (pullback.condition.symm.trans (Category.assoc _ _ _).symm) ≫ e0.inv)
          (pullback.fst (jW ≫ πp) V.hom) (by
            rw [Category.assoc, he0_inv_w, pullback.lift_snd])
        hom_inv_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← cancel_mono e0.hom]
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
            apply pullback.hom_ext
            · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
            · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, he0_w,
                pullback.condition]
          · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
        inv_hom_id := by
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
          · simp only [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc,
              Iso.inv_hom_id_assoc, pullback.lift_fst, Category.id_comp] }
    let eLaur : (jW.smallEtaleBaseChange.obj (πp.smallEtaleBaseChange.obj V)).left ≅
        Spec (.of (Localization.Away (Polynomial.X : B[X]))) :=
      e1 ≪≫ ePB2 ≪≫ projSpacePuncturedOpenComplProjPullbackIsoSpecLaurent R B d k ψ
    have hLaurFst : (projSpacePuncturedOpenComplProjPullbackIsoSpecLaurent R B d k ψ).inv ≫
          pullback.fst (jW ≫ πp) V.hom ≫ jW =
        jLoc ≫ (projSpacePuncturedProjPullbackIsoSpecPoly R B d k ψ).inv ≫
          pullback.fst πp V.hom := by
      have h1 : (projSpacePuncturedOpenComplProjPullbackIsoSpecLaurent R B d k ψ).inv ≫
          pullback.fst (jW ≫ πp) V.hom = IsOpenImmersion.lift D.openComplPullback.ι _ _ :=
        IsPullback.isoPullback_hom_fst _
      exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ jW) h1).trans <|
        (IsOpenImmersion.lift_fac D.openComplPullback.ι _ _).trans <|
          congrArg (jLoc ≫ ·) (IsPullback.isoPullback_hom_fst _).symm
    have hLaurSnd : (projSpacePuncturedOpenComplProjPullbackIsoSpecLaurent R B d k ψ).inv ≫
          pullback.snd (jW ≫ πp) V.hom =
        jLoc ≫ (projSpacePuncturedProjPullbackIsoSpecPoly R B d k ψ).inv ≫
          pullback.snd πp V.hom := by
      have h1 : (projSpacePuncturedOpenComplProjPullbackIsoSpecLaurent R B d k ψ).inv ≫
          pullback.snd (jW ≫ πp) V.hom =
          jLoc ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* B[X])) :=
        IsPullback.isoPullback_hom_snd _
      exact h1.trans (congrArg (jLoc ≫ ·) (IsPullback.isoPullback_hom_snd _).symm)
    let trV : (jW.smallEtaleBaseChange.obj (πp.smallEtaleBaseChange.obj V)).left ⟶
        (πp.smallEtaleBaseChange.obj V).left :=
      smallEtaleBaseChangeProj jW (πp.smallEtaleBaseChange.obj V)
    have hcomm : eLaur.inv ≫ trV ≫ ePoly.hom = jLoc := by
      let isoP := projSpacePuncturedProjPullbackIsoSpecPoly R B d k ψ
      let isoL := projSpacePuncturedOpenComplProjPullbackIsoSpecLaurent R B d k ψ
      rw [← cancel_mono isoP.inv]
      have hA : (ePB2.inv ≫ e1.inv) ≫ e1.hom ≫
            pullback.fst (πp.smallEtaleBaseChange.obj V).hom jW =
          ePB2.inv ≫ pullback.fst (πp.smallEtaleBaseChange.obj V).hom jW :=
        (Category.assoc _ _ _).trans (congrArg (ePB2.inv ≫ ·) (Iso.inv_hom_id_assoc e1 _))
      have hB : ((pullbackSymmetry V.hom πp).hom ≫ isoP.hom) ≫ isoP.inv =
          (pullbackSymmetry V.hom πp).hom :=
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) isoP.hom_inv_id).trans (Category.comp_id _))
      have hLHS : (eLaur.inv ≫ trV ≫ ePoly.hom) ≫ isoP.inv =
          isoL.inv ≫ ePB2.inv ≫ pullback.fst (πp.smallEtaleBaseChange.obj V).hom jW ≫
            e0.hom ≫ (pullbackSymmetry V.hom πp).hom := by
        change ((isoL.inv ≫ ePB2.inv ≫ e1.inv) ≫
            (smallEtaleBaseChangeProj jW (πp.smallEtaleBaseChange.obj V)) ≫
            (e0.hom ≫ (pullbackSymmetry V.hom πp).hom ≫ isoP.hom)) ≫ isoP.inv = _
        rw [smallEtaleBaseChangeProj_eq]
        change ((isoL.inv ≫ ePB2.inv ≫ e1.inv) ≫ (e1.hom ≫ pullback.fst _ jW) ≫
            (e0.hom ≫ (pullbackSymmetry V.hom πp).hom ≫ isoP.hom)) ≫ isoP.inv = _
        have hstep1 : (e0.hom ≫ (pullbackSymmetry V.hom πp).hom ≫ isoP.hom) ≫ isoP.inv =
            e0.hom ≫ (pullbackSymmetry V.hom πp).hom :=
          (Category.assoc _ _ _).trans (congrArg (e0.hom ≫ ·) hB)
        have hstep2 : ((ePB2.inv ≫ e1.inv) ≫ (e1.hom ≫ pullback.fst _ jW)) ≫
              (e0.hom ≫ (pullbackSymmetry V.hom πp).hom) =
            ePB2.inv ≫ pullback.fst _ jW ≫ e0.hom ≫ (pullbackSymmetry V.hom πp).hom :=
          (congrArg (· ≫ (e0.hom ≫ (pullbackSymmetry V.hom πp).hom)) hA).trans
            (Category.assoc _ _ _)
        exact (Category.assoc _ _ _).trans <|
          (congrArg (isoL.inv ≫ ·) <|
            (Category.assoc _ _ _).trans <|
              (congrArg ((ePB2.inv ≫ e1.inv) ≫ ·) <|
                (Category.assoc _ _ _).trans <|
                  congrArg ((e1.hom ≫ pullback.fst _ jW) ≫ ·) hstep1).trans <|
                (Category.assoc _ _ _).symm.trans hstep2)
      refine hLHS.trans (pullback.hom_ext ?_ ?_)
      · have h1 : ePB2.inv ≫ pullback.fst _ jW ≫ e0.hom ≫ pullback.snd V.hom πp =
            pullback.fst (jW ≫ πp) V.hom ≫ jW :=
          (pullback.lift_fst_assoc _ _ _ _).trans <| (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc e0 _)).trans (pullback.lift_snd _ _ _)
        exact (Category.assoc _ _ _).trans <| (congrArg (isoL.inv ≫ ·) <|
          (Category.assoc _ _ _).trans <| (congrArg (ePB2.inv ≫ ·) <|
            (Category.assoc _ _ _).trans <| (congrArg (pullback.fst _ jW ≫ ·) <|
              (Category.assoc _ _ _).trans <|
                congrArg (e0.hom ≫ ·) (pullbackSymmetry_hom_comp_fst V.hom πp))).trans h1).trans
          (hLaurFst.trans (Category.assoc _ _ _).symm)
      · have h2 : ePB2.inv ≫ pullback.fst _ jW ≫ e0.hom ≫ pullback.fst V.hom πp =
            pullback.snd (jW ≫ πp) V.hom :=
          (pullback.lift_fst_assoc _ _ _ _).trans <| (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc e0 _)).trans (pullback.lift_fst _ _ _)
        exact (Category.assoc _ _ _).trans <| (congrArg (isoL.inv ≫ ·) <|
          (Category.assoc _ _ _).trans <| (congrArg (ePB2.inv ≫ ·) <|
            (Category.assoc _ _ _).trans <| (congrArg (pullback.fst _ jW ≫ ·) <|
              (Category.assoc _ _ _).trans <|
                congrArg (e0.hom ≫ ·) (pullbackSymmetry_hom_comp_snd V.hom πp))).trans h2).trans
          (hLaurSnd.trans (Category.assoc _ _ _).symm)
    let eR1 : B[X] ≃+* Γ((πp.smallEtaleBaseChange.obj V).left, ⊤) :=
      ((Scheme.ΓSpecIso (.of B[X])).symm ≪≫ Scheme.Γ.mapIso ePoly.op).commRingCatIsoToRingEquiv
    let eR2 : Localization.Away (Polynomial.X : B[X]) ≃+*
        Γ((jW.smallEtaleBaseChange.obj (πp.smallEtaleBaseChange.obj V)).left, ⊤) :=
      ((Scheme.ΓSpecIso (.of _)).symm ≪≫ Scheme.Γ.mapIso eLaur.op).commRingCatIsoToRingEquiv
    have hring_comm : ∀ p : B[X],
        trV.appTop (eR1 p) =
          eR2 (algebraMap B[X] (Localization.Away (Polynomial.X : B[X])) p) := fun p ↦ by
      have h2 := ConcreteCategory.congr_hom (show (Scheme.ΓSpecIso (.of B[X])).inv ≫
          ePoly.hom.appTop ≫ trV.appTop ≫ eLaur.inv.appTop =
            CommRingCat.ofHom (algebraMap B[X] _) ≫
              (Scheme.ΓSpecIso (.of (Localization.Away (Polynomial.X : B[X])))).inv by
        rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, Category.assoc, hcomm]
        exact (Scheme.ΓSpecIso_inv_naturality _).symm) p
      have h3 := congrArg eLaur.hom.appTop h2
      simp only [ConcreteCategory.comp_apply] at h3
      have hcancel : ∀ y : Γ((jW.smallEtaleBaseChange.obj
            (πp.smallEtaleBaseChange.obj V)).left, ⊤),
          eLaur.hom.appTop (eLaur.inv.appTop y) = y := fun y ↦ by
        rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id,
          Scheme.Hom.id_appTop, ConcreteCategory.id_apply]
      rw [hcancel] at h3; exact h3
    have hnB : IsUnit (n : B) := by
      simpa only [map_natCast] using (hn.map (algebraMap R _)).map ψ
    have hbij_alg : Function.Bijective (fun x : Additive (rootsOfUnity n
          Γ((πp.smallEtaleBaseChange.obj V).left, ⊤)) ↦
        Additive.ofMul (restrictRootsOfUnity trV.appTop.hom n x.toMul)) := by
      let mkE {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂] (e : A₁ ≃+* A₂) :
          Additive (rootsOfUnity n A₁) ≃ Additive (rootsOfUnity n A₂) :=
        { toFun := fun z ↦ Additive.ofMul (restrictRootsOfUnity e.toRingHom n z.toMul)
          invFun := fun z ↦ Additive.ofMul (restrictRootsOfUnity e.symm.toRingHom n z.toMul)
          left_inv := fun z ↦ Additive.toMul.injective (Subtype.ext (Units.ext
            (e.symm_apply_apply z.toMul.1.1)))
          right_inv := fun z ↦ Additive.toMul.injective (Subtype.ext (Units.ext
            (e.apply_symm_apply z.toMul.1.1))) }
      let f1 := mkE eR1; let f2 := mkE eR2
      have hsq : (fun x : Additive (rootsOfUnity n
              Γ((πp.smallEtaleBaseChange.obj V).left, ⊤)) ↦
            Additive.ofMul (restrictRootsOfUnity trV.appTop.hom n x.toMul)) ∘ f1 =
          f2 ∘ (fun z : Additive (rootsOfUnity n B[X]) ↦
            Additive.ofMul (restrictRootsOfUnity
              (algebraMap B[X] (Localization.Away (Polynomial.X : B[X]))) n z.toMul)) :=
        funext fun z ↦ Additive.toMul.injective (Subtype.ext (Units.ext
          (hring_comm z.toMul.1.1)))
      have hloc_bij : Function.Bijective (fun z : Additive (rootsOfUnity n B[X]) ↦
          Additive.ofMul (restrictRootsOfUnity
            (algebraMap B[X] (Localization.Away (Polynomial.X : B[X]))) n z.toMul)) :=
        Additive.ofMul.bijective.comp
          ((bijective_restrictRootsOfUnity_poly_to_awayX B n hnB).comp Additive.toMul.bijective)
      exact (Function.Bijective.of_comp_iff _ f1.bijective).mp (hsq ▸ f2.bijective.comp hloc_bij)
    exact hbij_alg
  have hcov (U : H.Etale) (x : U.left) :
      ∃ (V : H.Etale) (f : V ⟶ U),
        x ∈ Set.range f.left ∧ Function.Bijective (φ'.hom.app (op V)) := by
    have hmem : U.hom x ∈ ⨆ k : Fin d, Proj.basicOpen (projSpaceGrading R d)
        (projSpaceCoord R d k) := by rw [iSup_projSpaceCoord_basicOpen]; trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
    have hxk : x ∈ U.hom ⁻¹ᵁ (Proj.awayι (projSpaceGrading R d) (projSpaceCoord R d k)
        (projSpaceCoord_mem R d k) one_pos).opensRange := by
      rw [Proj.opensRange_awayι]; exact hk
    obtain ⟨B, iB, _, hxB, hsubB⟩ := Scheme.exists_affine_mem_range_and_range_subset hxk
    have hrange : Set.range (iB ≫ U.hom) ⊆ Set.range (Proj.awayι (projSpaceGrading R d)
        (projSpaceCoord R d k) (projSpaceCoord_mem R d k) one_pos) := by
      rintro _ ⟨z, rfl⟩; exact hsubB ⟨z, rfl⟩
    let liftB := IsOpenImmersion.lift (Proj.awayι (projSpaceGrading R d) (projSpaceCoord R d k)
      (projSpaceCoord_mem R d k) one_pos) (iB ≫ U.hom) hrange
    let ψ : Away (projSpaceGrading R d) (projSpaceCoord R d k) →+* B :=
      (Scheme.Spec.preimage liftB).unop.hom
    have hψ_eq : Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (projSpaceGrading R d) (projSpaceCoord R d k)
          (projSpaceCoord_mem R d k) one_pos = iB ≫ U.hom := by
      rw [show Spec.map (CommRingCat.ofHom ψ) = liftB from Scheme.Spec.map_preimage liftB]
      exact IsOpenImmersion.lift_fac _ _ _
    have : Etale U.hom := U.prop
    have hEt : Etale (Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (projSpaceGrading R d) (projSpaceCoord R d k)
          (projSpaceCoord_mem R d k) one_pos) := hψ_eq.symm ▸ inferInstance
    let V : H.Etale := @Scheme.Etale.mk _ _ _ hEt
    let fV : V ⟶ U := MorphismProperty.Over.homMk iB hψ_eq.symm
    exact ⟨V, fV, hxB, hbij_chart k B ψ hEt⟩
  let U_H := forgetModSheaf H Λ
  have hMonoAb : Mono (U_H.map φ') := ⟨fun {Z} g₁ g₂ hg ↦ Sheaf.hom_ext <| NatTrans.ext <|
    funext fun U ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun z ↦ by
      choose V f hf hbij using hcov U.unop
      have hS : Sieve.ofArrows V f ∈ H.smallEtaleTopology U.unop :=
        (Scheme.mem_smallEtaleTopology_iff _).mpr fun x ↦
          let ⟨y, hy⟩ := hf x; ⟨V x, f x, y, Sieve.ofArrows_mk _ _ x, hy⟩
      have hsep := ((isSheaf_iff_isSheaf_of_type _ _).mp
        ((sheafCompose H.smallEtaleTopology (forget AddCommGrpCat.{u})).obj
          (U_H.obj ((πp.smallEtalePushforward (ModuleCat.{u} Λ)).obj μW))).property).isSeparated
        (Sieve.ofArrows V f) hS
      refine hsep.ext fun W m hm ↦ ?_
      obtain ⟨_, u, _, ⟨x⟩, rfl⟩ := hm
      have h1 : φ'.hom.app (op (V x)) ((g₁.hom.app U z) |>
          ((πp.smallEtalePushforward (ModuleCat.{u} Λ)).obj μW).obj.map (f x).op) =
          φ'.hom.app (op (V x)) ((g₂.hom.app U z) |>
          ((πp.smallEtalePushforward (ModuleCat.{u} Λ)).obj μW).obj.map (f x).op) := by
        have hn1 := ConcreteCategory.congr_hom (φ'.hom.naturality (f x).op) (g₁.hom.app U z)
        have hn2 := ConcreteCategory.congr_hom (φ'.hom.naturality (f x).op) (g₂.hom.app U z)
        simp only [ConcreteCategory.comp_apply] at hn1 hn2
        have hEq : φ'.hom.app U (g₁.hom.app U z) = φ'.hom.app U (g₂.hom.app U z) := by
          have h := ConcreteCategory.congr_hom (congrArg (fun τ ↦ τ.hom.app U) hg) z
          rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
            NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
            ConcreteCategory.comp_apply] at h; exact h
        exact hn1.trans ((congrArg (((πp.smallEtalePushforward (ModuleCat.{u} Λ)).obj
          ((jW.smallEtalePushforward (ModuleCat.{u} Λ)).obj μWo)).obj.map (f x).op) hEq).trans
          hn2.symm)
      have hVx := (hbij x).1 h1
      change (((πp.smallEtalePushforward (ModuleCat.{u} Λ)).obj μW).obj.map (u ≫ f x).op)
          (g₁.hom.app U z) =
        (((πp.smallEtalePushforward (ModuleCat.{u} Λ)).obj μW).obj.map (u ≫ f x).op)
          (g₂.hom.app U z)
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hVx]⟩
  have hSurjAb : Sheaf.IsLocallySurjective (U_H.map φ') := ⟨fun {U} s ↦ by
    choose V f hf hbij using hcov U
    rw [Scheme.mem_smallEtaleTopology_iff]; intro x; obtain ⟨y, hy⟩ := hf x
    obtain ⟨t, ht⟩ := (hbij x).2 ((((πp.smallEtalePushforward (ModuleCat.{u} Λ)).obj
      ((jW.smallEtalePushforward (ModuleCat.{u} Λ)).obj μWo)).obj.map (f x).op) s)
    exact ⟨V x, f x, y, ⟨t, ht⟩, hy⟩⟩
  have : Epi (U_H.map φ') := Sheaf.epi_of_isLocallySurjective (U_H.map φ')
  have hIsoAb : IsIso (U_H.map φ') := isIso_of_mono_of_epi (U_H.map φ')
  refine isIso_of_forall_isIso_etaleStalk φ' fun Ω _ _ s ↦ ?_
  have eS := (Scheme.pointSmallEtale s).sheafFiberCompIso
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
  have hNat := eS.hom.naturality φ'; dsimp only [Functor.comp_map] at hNat
  have : IsIso ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map ((etaleStalk Λ s).map φ')) := by
    have : IsIso (eS.hom.app _ ≫ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        ((etaleStalk Λ s).map φ')) := hNat ▸ inferInstance
    exact IsIso.of_isIso_comp_left (eS.hom.app _) _
  exact isIso_of_reflects_iso _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})

end LaurentRootsAndOpenRestrict

-- Concrete unconditional ground witness over `ℚ`
private theorem laurent_roots_rat_witness :
    Function.Bijective (restrictRootsOfUnity (LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]) 2) ∧
      Function.Bijective (restrictRootsOfUnity
        (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))) 2) :=
  ⟨bijective_restrictRootsOfUnity_laurent ℚ 2 (isUnit_iff_ne_zero.mpr (by norm_num)),
   bijective_restrictRootsOfUnity_poly_to_awayX ℚ 2 (isUnit_iff_ne_zero.mpr (by norm_num))⟩

end PaperLib
