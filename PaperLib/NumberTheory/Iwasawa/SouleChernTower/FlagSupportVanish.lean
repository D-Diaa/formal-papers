/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLerayHirsch
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivTateRing
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivClosedSupport
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivOpenExtend
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivTatePullback

/-!
# Grothendieck–Fulton Equivariant Filtration Support Vanishing

Following A. Grothendieck (*Bull. Soc. Math. France* **86** (1958), 137–154; SGA 4, Exposés IV &
VIII, LNM **269**–**270**, 1972), P. Berthelot–A. Grothendieck–L. Illusie (SGA 6, LNM **225**,
1971), J. S. Milne (*Étale Cohomology*, Princeton Math. Ser. **33**, 1980, Ch. II–III), W. Fulton
(*Intersection Theory*, 2nd ed., Springer, 1998, Ch. 3), and C. Soulé (*Invent. Math.* **55**
(1979), 251–295), this module proves unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. **Pullback Composition Isomorphisms**: canonical natural isomorphisms
   `g^* ∘ f^* ≅ (f ≫ g)^*` on `EquivModSheaf` compatible with the closed-support unit morphism.
2. **Grothendieck–Fulton Equivariant Filtration Support Vanishing (`equivSupportVanish_prod`)**:
   for an $H$-equivariant decreasing chain of closed subschemes
   $Y = Z_0 \supseteq Z_1 \supseteq \cdots \supseteq Z_N = \emptyset$ and homogeneous classes
   $\beta_t \in \mathrm{Ext}^{2 d_t}(\mathbf{1}_Y, \mu_n^{\otimes d_t})$ vanishing on each stratum
   $Z_t \setminus Z_{t+1}$, their product $\prod_{t=0}^{N-1} \beta_t = 0$ in
   `EquivEvenTateRing H Y ρY n hnY`.
3. **Ground Realizations (`r = 3, 5`) and Drop-Empty Sharpness**: explicit nontrivial $N = 2$
   product vanishings over $\mathrm{Spec}((\mathbb{Z}/7\mathbb{Z})^2)$ and
   $\mathrm{Spec}((\mathbb{Z}/11\mathbb{Z})^2)$, plus sharpness when $Z_N = \emptyset$ is dropped.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal Abelian
  Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TauCeti TauCeti.AlgebraicGeometry.Scheme
  PaperLib.AlgebraicGeometry.Cohomology.Etale
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLerayHirsch
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivTateRing
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivClosedSupport
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivOpenExtend
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivTatePullback
open scoped TensorProduct ZeroObject BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.FlagSupportVanish

universe u

private abbrev ETop := @equivEtaleTopology
private abbrev EBC := @equivBaseChangeFunctor
private abbrev ModSh := @EquivModSheaf
private abbrev MMod (n : ℕ) := ModuleCat.{u} (ZModULift.{u} n)
private abbrev S2P := @sheafToPresheaf
private abbrev cA := @congrArg
private abbrev cH := @ConcreteCategory.congr_hom

private lemma sh_ext {C A : Type*} [Category* C] [Category* A] {J : GrothendieckTopology C}
    {F G : Sheaf J A} {f g : F ⟶ G} (h : ∀ V, f.hom.app V = g.hom.app V) : f = g :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext h
private lemma aut_hom_one {X : Scheme.{u}} {H : Type u} [Group H] (ρ : H →* Aut X) :
    (ρ 1).asIso.hom = 𝟙 X := by rw [map_one, Aut.one_asIso]; rfl

section PullbackCompIso
variable {H : Type u} [Group H]
variable {X Y Z : Scheme.{u}} {ρX : H →* Aut X} {ρY : H →* Aut Y} {ρZ : H →* Aut Z}

private lemma sq2 {C : Type*} [Category* C] {A B D E F G H I : C} {a : A ⟶ B} {e : B ⟶ D}
    {p : D ⟶ I} {q : B ⟶ E} {r : E ⟶ I} {s : A ⟶ F} {t : F ⟶ E} {u : F ⟶ G} {v : G ⟶ I}
    {b : A ⟶ H} {c : H ⟶ D} {w : H ⟶ G} (h1 : e ≫ p = q ≫ r) (h2 : b ≫ w = s ≫ u)
    (h3 : a ≫ q = s ≫ t) (h4 : t ≫ r = u ≫ v) (h5 : c ≫ p = w ≫ v) :
    (a ≫ e) ≫ p = (b ≫ c) ≫ p := by
  rw [assoc, h1, ← assoc, h3, assoc, h4, ← assoc, ← h2, assoc, ← h5, ← assoc]

private lemma sq1 {C : Type*} [Category* C] {A B D E J K : C} {a : A ⟶ B} {e : B ⟶ D}
    {p : D ⟶ K} {q : B ⟶ K} {s : A ⟶ J} {k : J ⟶ K} {b : A ⟶ E} {c : E ⟶ D} {r : E ⟶ J}
    (h1 : e ≫ p = q) (h2 : b ≫ r = s) (h3 : a ≫ q = s ≫ k) (h4 : c ≫ p = r ≫ k) :
    (a ≫ e) ≫ p = (b ≫ c) ≫ p := by
  rw [assoc, h1, h3, ← h2, assoc, ← h4, ← assoc]

private def equivBaseChangeCompSiteIso (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
    (hg : ∀ h, (ρY h).asIso.hom ≫ g = g ≫ (ρZ h).asIso.hom)
    (hfg : ∀ h, (ρX h).asIso.hom ≫ (f ≫ g) = (f ≫ g) ≫ (ρZ h).asIso.hom) :
    EBC g hg ⋙ EBC f hf ≅ EBC (f ≫ g) hfg :=
  NatIso.ofComponents (fun V ↦
    let e := pullbackLeftPullbackSndIso V.toEtale.hom g f
    { hom := ⟨1, e.hom, (cA (pullback.snd _ f ≫ ·) (aut_hom_one ρX)).trans <|
        (comp_id _).trans (pullbackLeftPullbackSndIso_hom_snd ..).symm⟩
      inv := ⟨1, e.inv, (cA (pullback.snd _ (f ≫ g) ≫ ·) (aut_hom_one ρX)).trans <|
        (comp_id _).trans (pullbackLeftPullbackSndIso_inv_snd_snd ..).symm⟩
      hom_inv_id := EquivEtaleHom.hom_ext H X ρX (mul_one 1) e.hom_inv_id
      inv_hom_id := EquivEtaleHom.hom_ext H X ρX (mul_one 1) e.inv_hom_id }) fun {V W} ψ ↦
    EquivEtaleHom.hom_ext H X ρX ((one_mul ψ.groupElem).trans (mul_one _).symm) <|
      pullback.hom_ext
        (sq2 (pullbackLeftPullbackSndIso_hom_fst W.toEtale.hom g f)
          (pullbackLeftPullbackSndIso_hom_fst V.toEtale.hom g f) (pullback.lift_fst _ _ _)
          (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _))
        (sq1 (pullbackLeftPullbackSndIso_hom_snd W.toEtale.hom g f)
          (pullbackLeftPullbackSndIso_hom_snd V.toEtale.hom g f) (pullback.lift_snd _ _ _)
          (pullback.lift_snd _ _ _))

private def equivPushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
    (hg : ∀ h, (ρY h).asIso.hom ≫ g = g ≫ (ρZ h).asIso.hom)
    (hfg : ∀ h, (ρX h).asIso.hom ≫ (f ≫ g) = (f ≫ g) ≫ (ρZ h).asIso.hom) (n : ℕ) :
    (EBC (f ≫ g) hfg).sheafPushforwardContinuous (MMod.{u} n) (ETop H Z ρZ) (ETop H X ρX) ≅
      (EBC f hf).sheafPushforwardContinuous (MMod.{u} n) (ETop H Y ρY) (ETop H X ρX) ⋙
        (EBC g hg).sheafPushforwardContinuous (MMod.{u} n) (ETop H Z ρZ) (ETop H Y ρY) :=
  let eS := equivBaseChangeCompSiteIso f g hf hg hfg
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk (Presheaf.IsSheaf (ETop H Z ρZ)) <|
    NatIso.ofComponents (fun V ↦ F.obj.mapIso (eS.app V.unop).op) fun {V W} ψ ↦ by
      change F.obj.map ((EBC (f ≫ g) hfg).map ψ.unop).op ≫ F.obj.map (eS.hom.app W.unop).op =
        F.obj.map (eS.hom.app V.unop).op ≫ F.obj.map ((EBC f hf).map ((EBC g hg).map ψ.unop)).op
      rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp, ← eS.hom.naturality ψ.unop]
      rfl)
    fun α ↦ sh_ext fun V ↦ (α.hom.naturality (eS.hom.app V.unop).op).symm

private lemma equivClosedUnitHom_comp_iso (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
    (hg : ∀ h, (ρY h).asIso.hom ≫ g = g ≫ (ρZ h).asIso.hom)
    (hfg : ∀ h, (ρX h).asIso.hom ≫ (f ≫ g) = (f ≫ g) ≫ (ρZ h).asIso.hom) (n : ℕ) :
    equivClosedUnitHom (f ≫ g) hfg n ≫ (equivPushforwardCompIso f g hf hg hfg n).hom.app (𝟙_ _) =
      equivClosedUnitHom g hg n ≫
        ((EBC g hg).sheafPushforwardContinuous (MMod.{u} n) (ETop H Z ρZ) (ETop H Y ρY)).map
          (equivClosedUnitHom f hf n) := by
  let Λ := ZModULift.{u} n; let eS := equivBaseChangeCompSiteIso f g hf hg hfg
  let ePF := equivPushforwardCompIso f g hf hg hfg n
  refine equivSheaf_unit_hom_ext Λ <| NatTrans.ext <| funext fun V ↦ ?_
  have hL := NatTrans.congr_app (equivPushforward_ε_hom Λ (EBC (f ≫ g) hfg)) V
  have hR := NatTrans.congr_app (equivPushforward_comp_ε_hom Λ (EBC g hg) (EBC f hf)) V
  exact (assoc ..).symm.trans <| (cA (· ≫ (ePF.hom.app (𝟙_ _)).hom.app V) hL).trans <|
    (((ε (S2P (ETop H X ρX) (MMod.{u} n))).naturality (eS.hom.app V.unop).op).symm.trans
      (id_comp _)).trans hR.symm

private def equivPullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
    (hg : ∀ h, (ρY h).asIso.hom ≫ g = g ≫ (ρZ h).asIso.hom)
    (hfg : ∀ h, (ρX h).asIso.hom ≫ (f ≫ g) = (f ≫ g) ≫ (ρZ h).asIso.hom) (n : ℕ) :
    (EBC g hg).sheafPullback (MMod.{u} n) (ETop H Z ρZ) (ETop H Y ρY) ⋙
        (EBC f hf).sheafPullback (MMod.{u} n) (ETop H Y ρY) (ETop H X ρX) ≅
      (EBC (f ≫ g) hfg).sheafPullback (MMod.{u} n) (ETop H Z ρZ) (ETop H X ρX) :=
  (conjugateIsoEquiv
    ((EBC (f ≫ g) hfg).sheafAdjunctionContinuous (MMod.{u} n) (ETop H Z ρZ) (ETop H X ρX))
    (((EBC g hg).sheafAdjunctionContinuous (MMod.{u} n) (ETop H Z ρZ) (ETop H Y ρY)).comp
      ((EBC f hf).sheafAdjunctionContinuous (MMod.{u} n) (ETop H Y ρY) (ETop H X ρX)))).symm
    (equivPushforwardCompIso f g hf hg hfg n)

end PullbackCompIso

/-! ### 2. Grothendieck–Fulton Equivariant Filtration Support Vanishing -/

section SupportVanishing

/-- **Equivariant Decreasing Closed Filtration**: a chain of `H`-equivariant closed subschemes
`Y = Z_0 ⊇ Z_1 ⊇ ⋯ ⊇ Z_N = ∅` over an `H`-scheme `(Y, ρY)`. -/
structure EquivClosedChain (H : Type u) [Group H] (Y : Scheme.{u}) (ρY : H →* Aut Y) (N : ℕ) where
  /-- Closed subscheme `Z_k` at stage `k ∈ {0, …, N}`. -/
  Z : Fin (N + 1) → Scheme.{u}
  /-- Group action `ρ_k` on `Z_k`. -/
  ρ : ∀ k : Fin (N + 1), H →* Aut (Z k)
  /-- Closed immersion `i_k : Z_k ⟶ Y`. -/
  incl : ∀ k : Fin (N + 1), Z k ⟶ Y
  /-- Each `i_k` is a closed immersion. -/
  closed_incl : ∀ k : Fin (N + 1), IsClosedImmersion (incl k)
  /-- Each `i_k` is `H`-equivariant. -/
  equiv_incl : ∀ (k : Fin (N + 1)) (h : H), (ρ k h).asIso.hom ≫ incl k = incl k ≫ (ρY h).asIso.hom
  /-- Transition closed immersion `s_k : Z_{k+1} ⟶ Z_k`. -/
  step : ∀ k : Fin N, Z k.succ ⟶ Z k.castSucc
  /-- Each transition `s_k` is a closed immersion. -/
  closed_step : ∀ k : Fin N, IsClosedImmersion (step k)
  /-- Each transition `s_k` is `H`-equivariant. -/
  equiv_step : ∀ (k : Fin N) (h : H),
    (ρ k.succ h).asIso.hom ≫ step k = step k ≫ (ρ k.castSucc h).asIso.hom
  /-- Compatibility `s_k ≫ i_k = i_{k+1}`. -/
  step_comp_incl : ∀ k : Fin N, step k ≫ incl k.castSucc = incl k.succ
  /-- Top covering condition `im(i_0) = Y`. -/
  cover_zero : Set.range (incl 0) = Set.univ
  /-- Bottom emptiness condition `Z_N = ∅`. -/
  empty_last : IsEmpty (Z (Fin.last N))

attribute [instance] EquivClosedChain.closed_incl EquivClosedChain.closed_step

variable {H : Type u} [Group H]

namespace EquivClosedChain
variable {Y : Scheme.{u}} {ρY : H →* Aut Y} {N : ℕ} (C : EquivClosedChain H Y ρY N)

/-- Locally closed stratum `Z_k \setminus Z_{k+1}` of an `EquivClosedChain`. -/
abbrev stratum (k : Fin N) : Scheme.{u} := equivOpenComplScheme (C.step k)

/-- Induced `H`-action on the locally closed stratum `Z_k \setminus Z_{k+1}`. -/
abbrev stratumAction (k : Fin N) : H →* Aut (C.stratum k) :=
  equivOpenComplAction (C.step k) (C.equiv_step k)

/-- Canonical locally closed immersion `Z_k \setminus Z_{k+1} ⟶ Y`. -/
@[expose] def stratumIncl (k : Fin N) : C.stratum k ⟶ Y :=
  equivOpenComplIncl (C.step k) ≫ C.incl k.castSucc

/-- Unfolding formula for `C.stratumIncl k`. -/
theorem stratumIncl_def (k : Fin N) :
    C.stratumIncl k = equivOpenComplIncl (C.step k) ≫ C.incl k.castSucc := rfl

/-- `C.stratumIncl k` is `H`-equivariant. -/
@[simp]
theorem stratumIncl_equivariant (k : Fin N) (h : H) :
    (C.stratumAction k h).asIso.hom ≫ C.stratumIncl k = C.stratumIncl k ≫ (ρY h).asIso.hom := by
  rw [C.stratumIncl_def, ← assoc, equivOpenComplIncl_equivariant (C.step k) (C.equiv_step k) h,
    assoc, C.equiv_incl, ← assoc]

end EquivClosedChain

private def equivClosedUnitSheaf_eqIso {Z Y : Scheme.{u}} {ρZ : H →* Aut Z} {ρY : H →* Aut Y}
    {f g : Z ⟶ Y} (hfg : f = g) (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
    (hg : ∀ h, (ρZ h).asIso.hom ≫ g = g ≫ (ρY h).asIso.hom) (n : ℕ) :
    equivClosedUnitSheaf f hf n ≅ equivClosedUnitSheaf g hg n := by
  subst hfg; exact Iso.refl _

private lemma equivClosedUnitHom_eqIso {Z Y : Scheme.{u}} {ρZ : H →* Aut Z} {ρY : H →* Aut Y}
    {f g : Z ⟶ Y} (hfg : f = g) (hf : ∀ h, (ρZ h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
    (hg : ∀ h, (ρZ h).asIso.hom ≫ g = g ≫ (ρY h).asIso.hom) (n : ℕ) :
    equivClosedUnitHom f hf n ≫ (equivClosedUnitSheaf_eqIso hfg hf hg n).hom =
      equivClosedUnitHom g hg n := by
  subst hfg; exact comp_id _

private def degPrefix {N : ℕ} (d : Fin N → ℕ) : (k : ℕ) → k ≤ N → ℕ
  | 0, _ => 0
  | k + 1, hk => d ⟨k, hk⟩ + degPrefix d k (Nat.le_of_lt hk)

private def prodPrefix {Y : Scheme.{u}} {ρY : H →* Aut Y} {N : ℕ} {n : ℕ}
    (hnY : IsUnit (n : Γ(Y, ⊤))) {d : Fin N → ℕ}
    (β : ∀ t : Fin N, EquivTateCohom H Y ρY n (2 * d t) (d t)) :
    (k : ℕ) → (hk : k ≤ N) → EquivTateCohom H Y ρY n (2 * degPrefix d k hk) (degPrefix d k hk)
  | 0, _ => equivTateOne H Y ρY n
  | k + 1, hk =>
    equivTateCup H Y ρY n hnY (by simp only [degPrefix]; omega) rfl (β ⟨k, hk⟩)
      (prodPrefix hnY β k (Nat.le_of_lt hk))

private lemma prodPrefix_zero {Y : Scheme.{u}} {ρY : H →* Aut Y} {N : ℕ} {n : ℕ}
    (hnY : IsUnit (n : Γ(Y, ⊤))) {d : Fin N → ℕ}
    (β : ∀ t : Fin N, EquivTateCohom H Y ρY n (2 * d t) (d t)) (hk : 0 ≤ N) :
    prodPrefix hnY β 0 hk = equivTateOne H Y ρY n := rfl

private lemma prodPrefix_succ {Y : Scheme.{u}} {ρY : H →* Aut Y} {N : ℕ} {n : ℕ}
    (hnY : IsUnit (n : Γ(Y, ⊤))) {d : Fin N → ℕ}
    (β : ∀ t : Fin N, EquivTateCohom H Y ρY n (2 * d t) (d t)) (k : ℕ) (hk : k + 1 ≤ N) :
    prodPrefix hnY β (k + 1) hk =
      equivTateCup H Y ρY n hnY (by simp only [degPrefix]; omega) rfl (β ⟨k, hk⟩)
        (prodPrefix hnY β k (Nat.le_of_lt hk)) := rfl

private lemma equivEvenTateOf_prodPrefix {Y : Scheme.{u}} {ρY : H →* Aut Y} {N : ℕ} {n : ℕ}
    (hnY : IsUnit (n : Γ(Y, ⊤))) {d : Fin N → ℕ}
    (β : ∀ t : Fin N, EquivTateCohom H Y ρY n (2 * d t) (d t)) :
    ∀ (k : ℕ) (hk : k ≤ N),
      equivEvenTateOf H Y ρY n hnY (degPrefix d k hk) (prodPrefix hnY β k hk) =
        ∏ t : Fin k, equivEvenTateOf H Y ρY n hnY (d ⟨t.1, Nat.lt_of_lt_of_le t.isLt hk⟩)
          (β ⟨t.1, Nat.lt_of_lt_of_le t.isLt hk⟩)
  | 0, _ => rfl
  | k + 1, hk => by
    have hmul := equivEvenTateOf_mul H Y ρY n hnY
      (a := d ⟨k, hk⟩) (b := degPrefix d k (Nat.le_of_lt hk))
      (β ⟨k, hk⟩) (prodPrefix hnY β k (Nat.le_of_lt hk))
    change equivEvenTateOf H Y ρY n hnY (d ⟨k, hk⟩ + degPrefix d k (Nat.le_of_lt hk))
        (equivTateCup H Y ρY n hnY (by omega) rfl (β ⟨k, hk⟩)
          (prodPrefix hnY β k (Nat.le_of_lt hk))) = _
    rw [← hmul, equivEvenTateOf_prodPrefix hnY β k (Nat.le_of_lt hk),
      Fin.prod_univ_castSucc, mul_comm]
    rfl

private lemma equivSupportVanish_step_βpush {Y : Scheme.{u}} {ρY : H →* Aut Y} {N : ℕ}
    (C : EquivClosedChain H Y ρY N) (n : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤)))
    (t : Fin N) (b : ℕ) (βt : EquivTateCohom H Y ρY n (2 * b) b)
    (hvan : equivTatePullbackHom (C.stratumIncl t) (C.stratumIncl_equivariant t) n (2 * b) b
      βt = 0) :
    let T := tateTwistEquivSheaf H Y ρY n b
    let Λk := equivClosedUnitSheaf (C.incl t.castSucc) (C.equiv_incl t.castSucc) n
    let uk := equivClosedUnitHom (C.incl t.castSucc) (C.equiv_incl t.castSucc) n
    ∃ βpush : Ext (equivClosedUnitSheaf (C.incl t.succ) (C.equiv_incl t.succ) n) (Λk ⊗ T) (2 * b),
      (Ext.mk₀ (equivClosedUnitHom (C.incl t.succ) (C.equiv_incl t.succ) n)).comp βpush
        (zero_add (2 * b)) = βt.comp (Ext.mk₀ ((λ_ T).inv ≫ (uk ▷ T))) (add_zero (2 * b)) := by
  let T := tateTwistEquivSheaf H Y ρY n b
  let kF := t.castSucc; let k1F := t.succ
  let ik := C.incl kF; let hik := C.equiv_incl kF
  let ik1 := C.incl k1F; let hik1 := C.equiv_incl k1F
  let s := C.step t; let hs := C.equiv_step t
  let j := equivOpenComplIncl s; let hj := equivOpenComplIncl_equivariant s hs
  let ι := C.stratumIncl t; let hι := C.stratumIncl_equivariant t
  let pbk := (EBC ik hik).sheafPullback (MMod.{u} n) (ETop H Y ρY) (ETop H (C.Z kF) (C.ρ kF))
  let pfk := (EBC ik hik).sheafPushforwardContinuous (MMod.{u} n) (ETop H Y ρY)
    (ETop H (C.Z kF) (C.ρ kF))
  let adjk := (EBC ik hik).sheafAdjunctionContinuous (MMod.{u} n) (ETop H Y ρY)
    (ETop H (C.Z kF) (C.ρ kF))
  let pbj := (EBC j hj).sheafPullback (MMod.{u} n) (ETop H (C.Z kF) (C.ρ kF))
    (ETop H (C.stratum t) (C.stratumAction t))
  let adjj := equivExtendByZeroAdj j hj (ZModULift.{u} n)
  let pbι := (EBC ι hι).sheafPullback (MMod.{u} n) (ETop H Y ρY)
    (ETop H (C.stratum t) (C.stratumAction t))
  have hnι : IsUnit (n : Γ(C.stratum t, ⊤)) := by
    simpa only [map_natCast] using hnY.map ι.appTop.hom
  have hpbι0 : βt.mapExactFunctor pbι = 0 :=
    mapExactFunctor_eq_zero_of_equivTatePullbackHom_eq_zero ι hι n (2 * b) b hnY hnι βt hvan
  let eComp : pbk ⋙ pbj ≅ pbι := equivPullbackCompIso j ik hj hik hι n
  have hpbkj0 : (βt.mapExactFunctor pbk).mapExactFunctor pbj = 0 := by
    have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp βt eComp.hom
    rw [hpbι0, Ext.comp_zero, Ext.comp_mapExactFunctor] at hnat
    have h2 := cA (fun z ↦ z.comp (Ext.mk₀ (eComp.inv.app T)) (add_zero (2 * b))) hnat
    rw [Ext.zero_comp, Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (eComp.hom.app T)),
      Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app, Ext.comp_mk₀_id] at h2
    exact h2
  let βk : Ext (𝟙_ _) (pbk.obj T) (2 * b) :=
    (Ext.mk₀ (inv (η pbk))).comp (βt.mapExactFunctor pbk) (zero_add (2 * b))
  have hβkj0 : βk.mapExactFunctor pbj = 0 := by
    dsimp only [βk]; rw [Ext.mapExactFunctor_comp, hpbkj0, Ext.comp_zero]
  let S := equivOpenClosedUnitShortComplex s hs n
  have hS := shortExact_equivOpenClosedUnitShortComplex s hs n
  have hSf0 : (Ext.mk₀ S.f).comp βk (zero_add (2 * b)) = 0 := by
    change (Ext.mk₀ (adjj.counit.app (𝟙_ _))).comp βk (zero_add (2 * b)) = 0
    have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp βk adjj.counit
    rw [Ext.comp_mapExactFunctor, hβkj0, Ext.mapExactFunctor_zero, Ext.zero_comp,
      Ext.id_mapExactFunctor] at hnat
    exact hnat.symm
  obtain ⟨βlift, hβlift⟩ := Ext.contravariant_sequence_exact₂ hS (pbk.obj T) βk hSf0
  have hsi : ∀ h, (C.ρ k1F h).asIso.hom ≫ (s ≫ ik) = (s ≫ ik) ≫ (ρY h).asIso.hom :=
    C.step_comp_incl t ▸ hik1
  let ePFs := equivPushforwardCompIso s ik hs hik hsi n
  have hunit_eq : equivClosedUnitHom (s ≫ ik) hsi n ≫ ePFs.hom.app (𝟙_ _) =
      equivClosedUnitHom ik hik n ≫ pfk.map S.g := equivClosedUnitHom_comp_iso s ik hs hik hsi n
  let eSI := equivClosedUnitSheaf_eqIso (C.step_comp_incl t).symm hik1 hsi n
  let ePush : equivClosedUnitSheaf ik1 hik1 n ≅ pfk.obj S.X₃ := eSI ≪≫ ePFs.app (𝟙_ _)
  have hePush_u : equivClosedUnitHom ik1 hik1 n ≫ ePush.hom =
      equivClosedUnitHom ik hik n ≫ pfk.map S.g :=
    (assoc ..).symm.trans <| (cA (· ≫ ePFs.hom.app (𝟙_ _))
      (equivClosedUnitHom_eqIso (C.step_comp_incl t).symm hik1 hsi n)).trans hunit_eq
  let Λk := equivClosedUnitSheaf ik hik n
  let uk := equivClosedUnitHom ik hik n
  let uk' : 𝟙_ (ModSh H Y ρY (ZModULift.{u} n)) ⟶ pfk.obj (𝟙_ _) := uk
  let projIso := equivClosedProjFormIso ik hik n T
  refine ⟨(Ext.mk₀ ePush.hom).comp
    ((βlift.mapExactFunctor pfk).comp (Ext.mk₀ projIso.inv) (add_zero (2 * b))) (zero_add (2 * b)),
    ?_⟩
  rw [← Ext.comp_assoc (Ext.mk₀ (equivClosedUnitHom ik1 hik1 n)) (Ext.mk₀ ePush.hom) _
      (zero_add 0) (zero_add (2 * b)) (zero_add (2 * b)),
    Ext.mk₀_comp_mk₀, hePush_u]
  have hstep1 : (Ext.mk₀ (uk' ≫ pfk.map S.g)).comp
      ((βlift.mapExactFunctor pfk).comp (Ext.mk₀ projIso.inv) (add_zero (2 * b)))
      (zero_add (2 * b)) =
      (Ext.mk₀ uk').comp ((βk.mapExactFunctor pfk).comp (Ext.mk₀ projIso.inv)
        (add_zero (2 * b))) (zero_add (2 * b)) := by
    have hmid : (Ext.mk₀ (pfk.map S.g)).comp
        ((βlift.mapExactFunctor pfk).comp (Ext.mk₀ projIso.inv) (add_zero (2 * b)))
        (zero_add (2 * b)) =
        (βk.mapExactFunctor pfk).comp (Ext.mk₀ projIso.inv) (add_zero (2 * b)) := by
      rw [← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (pfk.map S.g)) (βlift.mapExactFunctor pfk)
          (Ext.mk₀ projIso.inv) (zero_add (2 * b)),
        ← Ext.mapExactFunctor_mk₀, ← Ext.mapExactFunctor_comp, hβlift]
      rfl
    rw [← Ext.mk₀_comp_mk₀ uk' (pfk.map S.g),
      Ext.comp_assoc (Ext.mk₀ uk') (Ext.mk₀ (pfk.map S.g)) _
        (zero_add 0) (zero_add (2 * b)) (zero_add (2 * b))]
    exact cA ((Ext.mk₀ uk').comp · (zero_add (2 * b))) hmid
  refine hstep1.trans ?_
  dsimp only [βk]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ uk') _ (Ext.mk₀ projIso.inv) (zero_add (2 * b)),
    ← Ext.comp_assoc (Ext.mk₀ uk') (Ext.mk₀ (pfk.map (inv (η pbk)))) _ (zero_add 0)
      (zero_add (2 * b)) (zero_add (2 * b)), Ext.mk₀_comp_mk₀]
  have hukη : uk' ≫ pfk.map (inv (η pbk)) = adjk.unit.app (𝟙_ _) := by
    refine (cA (· ≫ pfk.map (inv (η pbk)))
      (Adjunction.unit_app_unit_comp_map_η (adj := adjk)).symm).trans ?_
    rw [assoc, ← pfk.map_comp, IsIso.hom_inv_id, pfk.map_id]; exact comp_id _
  rw [hukη, ← Ext.comp_mapExactFunctor βt pbk pfk,
    ← Ext.mapExactFunctor_comp_mk₀_natTransApp βt adjk.unit, Ext.id_mapExactFunctor,
    Ext.comp_assoc_of_third_deg_zero βt (Ext.mk₀ (adjk.unit.app T)), Ext.mk₀_comp_mk₀]
  have hproj : adjk.unit.app T ≫ projIso.inv = (λ_ T).inv ≫ (uk ▷ T) := by
    rw [← cancel_mono projIso.hom, assoc, Iso.inv_hom_id, comp_id, assoc]
    dsimp only [projIso, uk]
    rw [equivClosedProjFormIso_hom, equivClosedUnitHom_whiskerRight_projFormHom,
      Iso.inv_hom_id_assoc]
  exact cA (fun z ↦ βt.comp (Ext.mk₀ z) (add_zero (2 * b))) hproj

private lemma equivSupportVanish_step_cup {Y : Scheme.{u}} {ρY : H →* Aut Y}
    (n : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤))) {Λk Λk1 : ModSh H Y ρY (ZModULift.{u} n)}
    (uk : 𝟙_ _ ⟶ Λk) (uk1 : 𝟙_ _ ⟶ Λk1) (a b : ℕ)
    (βt : EquivTateCohom H Y ρY n (2 * b) b) (πk : EquivTateCohom H Y ρY n (2 * a) a)
    (γ : Ext Λk (tateTwistEquivSheaf H Y ρY n a) (2 * a))
    (hγ : (Ext.mk₀ uk).comp γ (zero_add (2 * a)) = πk)
    (βpush : Ext Λk1 (Λk ⊗ tateTwistEquivSheaf H Y ρY n b) (2 * b))
    (hβpush : (Ext.mk₀ uk1).comp βpush (zero_add (2 * b)) =
      βt.comp (Ext.mk₀ ((λ_ (tateTwistEquivSheaf H Y ρY n b)).inv ≫
        (uk ▷ tateTwistEquivSheaf H Y ρY n b))) (add_zero (2 * b))) :
    ∃ γ' : Ext Λk1 (tateTwistEquivSheaf H Y ρY n (b + a)) (2 * (b + a)),
      (Ext.mk₀ uk1).comp γ' (zero_add (2 * (b + a))) =
        equivTateCup H Y ρY n hnY (by omega) rfl βt πk := by
  let T (m : ℕ) := tateTwistEquivSheaf H Y ρY n m
  have ⟨_, _⟩ := exact_tensorLeft_of_isEquivStalkwiseFlat (ZModULift.{u} n)
    (isEquivStalkwiseFlat_tateTwistEquivSheaf H Y ρY n hnY b)
  let mulIso := tateTwistEquivMulIsoOfEq H Y ρY n (rfl : b + a = b + a)
  let γ' : Ext Λk1 (T (b + a)) (2 * (b + a)) :=
    (βpush.comp (Ext.mk₀ (β_ Λk (T b)).hom) (add_zero (2 * b))).comp
      ((γ.mapExactFunctor (tensorLeft (T b))).comp (Ext.mk₀ mulIso.hom) (add_zero (2 * a)))
      (by omega)
  refine ⟨γ', ?_⟩
  rw [equivTateCup_apply, yonedaExtCup_apply]
  dsimp only [γ']
  rw [← Ext.comp_assoc (Ext.mk₀ uk1) (βpush.comp (Ext.mk₀ (β_ Λk (T b)).hom) (add_zero (2 * b)))
        ((γ.mapExactFunctor (tensorLeft (T b))).comp (Ext.mk₀ mulIso.hom) (add_zero (2 * a)))
        (zero_add (2 * b)) (by omega) (by omega),
    ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ uk1) βpush (Ext.mk₀ (β_ Λk (T b)).hom)
      (zero_add (2 * b)),
    hβpush, Ext.comp_assoc_of_third_deg_zero βt _, Ext.mk₀_comp_mk₀, assoc,
    braiding_naturality_left uk (T b), ← assoc (λ_ (T b)).inv, leftUnitor_inv_braiding (T b),
    ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero βt (Ext.mk₀ (ρ_ (T b)).inv) (Ext.mk₀ (T b ◁ uk))
      (add_zero (2 * b)),
    Ext.comp_assoc_of_second_deg_zero (βt.comp (Ext.mk₀ (ρ_ (T b)).inv) (add_zero (2 * b)))
      (Ext.mk₀ (T b ◁ uk)) _ (by omega),
    ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (T b ◁ uk)) (γ.mapExactFunctor (tensorLeft (T b)))
      (Ext.mk₀ mulIso.hom) (zero_add (2 * a)),
    show (Ext.mk₀ (T b ◁ uk)).comp (γ.mapExactFunctor (tensorLeft (T b))) (zero_add (2 * a)) =
      ((Ext.mk₀ uk).comp γ (zero_add (2 * a))).mapExactFunctor (tensorLeft (T b)) by
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]; rfl,
    hγ, Ext.comp_assoc_of_second_deg_zero βt (Ext.mk₀ (ρ_ (T b)).inv) _ (by omega),
    ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (ρ_ (T b)).inv)
      (πk.mapExactFunctor (tensorLeft (T b))) (Ext.mk₀ mulIso.hom) (zero_add (2 * a)),
    ← Ext.comp_assoc_of_third_deg_zero βt _ (Ext.mk₀ mulIso.hom) (by omega)]

/-- **Master Grothendieck–Fulton Equivariant Filtration Support-Vanishing Theorem**:
for any `H`-equivariant closed filtration `Y = Z_0 ⊇ Z_1 ⊇ ⋯ ⊇ Z_N = ∅` and homogeneous classes
`β_t ∈ H^{2 d_t}_H(Y, μ_n^{⊗ d_t})` whose equivariant pullbacks to `Z_t \setminus Z_{t+1}` vanish,
their product vanishes in `EquivEvenTateRing H Y ρY n hnY`. -/
theorem equivSupportVanish_prod {Y : Scheme.{u}} {ρY : H →* Aut Y} {N : ℕ}
    (C : EquivClosedChain H Y ρY N) (n : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤)))
    (d : Fin N → ℕ) (β : ∀ t : Fin N, EquivTateCohom H Y ρY n (2 * d t) (d t))
    (hvanish : ∀ t : Fin N,
      equivTatePullbackHom (C.stratumIncl t) (C.stratumIncl_equivariant t) n (2 * d t) (d t)
        (β t) = 0) :
    ∏ t : Fin N, equivEvenTateOf H Y ρY n hnY (d t) (β t) = 0 := by
  let T (m : ℕ) := tateTwistEquivSheaf H Y ρY n m
  have hLift : ∀ (k : ℕ) (hk : k ≤ N),
      let kF : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      ∃ γ : Ext (equivClosedUnitSheaf (C.incl kF) (C.equiv_incl kF) n)
          (T (degPrefix d k hk)) (2 * degPrefix d k hk),
        (Ext.mk₀ (equivClosedUnitHom (C.incl kF) (C.equiv_incl kF) n)).comp γ (zero_add _) =
          prodPrefix hnY β k hk := by
    intro k
    induction k with
    | zero =>
      intro hk
      let k0 : Fin (N + 1) := ⟨0, Nat.lt_succ_of_le hk⟩
      have hu0 : IsIso (equivClosedUnitHom (C.incl k0) (C.equiv_incl k0) n) :=
        isIso_of_forall_equivStalk H Y ρY (ZModULift.{u} n) _ fun y ↦
          isIso_equivStalk_closedUnitHom_of_mem (C.incl k0) (C.equiv_incl k0) n y
            (C.cover_zero.symm ▸ Set.mem_univ y)
      refine ⟨Ext.mk₀ (@inv _ _ _ _ _ hu0), ?_⟩
      change (Ext.mk₀ (equivClosedUnitHom (C.incl k0) (C.equiv_incl k0) n)).comp
        (Ext.mk₀ (@inv _ _ _ _ _ hu0)) (zero_add 0) = Ext.mk₀ (𝟙 _)
      rw [Ext.mk₀_comp_mk₀, @IsIso.hom_inv_id _ _ _ _ _ hu0]
    | succ k ih =>
      intro hk
      let t : Fin N := ⟨k, hk⟩
      obtain ⟨γ, hγ⟩ := ih (Nat.le_of_lt hk)
      obtain ⟨βpush, hβpush⟩ := equivSupportVanish_step_βpush C n hnY t (d t) (β t) (hvanish t)
      obtain ⟨γ', hγ'⟩ := equivSupportVanish_step_cup n hnY
        (equivClosedUnitHom (C.incl t.castSucc) (C.equiv_incl t.castSucc) n)
        (equivClosedUnitHom (C.incl t.succ) (C.equiv_incl t.succ) n)
        (degPrefix d k (Nat.le_of_lt hk)) (d t) (β t) (prodPrefix hnY β k (Nat.le_of_lt hk))
        γ hγ βpush hβpush
      exact ⟨γ', hγ'.trans (prodPrefix_succ hnY β k hk).symm⟩
  obtain ⟨γN, hγN⟩ := hLift N le_rfl
  have hZ : IsZero (equivClosedUnitSheaf (C.incl (Fin.last N)) (C.equiv_incl (Fin.last N)) n) :=
    isZero_of_forall_equivStalk H Y ρY (ZModULift.{u} n) fun y ↦
      isZero_equivStalk_closedPushforward_of_notMem (C.incl (Fin.last N)) (C.equiv_incl _) n (𝟙_ _)
        y fun ⟨z, _⟩ ↦ C.empty_last.elim z
  have huN : equivClosedUnitHom (C.incl (Fin.last N)) (C.equiv_incl (Fin.last N)) n = 0 :=
    hZ.eq_of_tgt _ _
  have hp0 : prodPrefix hnY β N le_rfl = 0 := by
    rw [← hγN]
    change (Ext.mk₀ (equivClosedUnitHom (C.incl (Fin.last N))
      (C.equiv_incl (Fin.last N)) n)).comp γN (zero_add _) = 0
    rw [huN, Ext.mk₀_zero, Ext.zero_comp]
  rw [← equivEvenTateOf_prodPrefix hnY β N le_rfl]
  exact (cA (equivEvenTateOf H Y ρY n hnY (degPrefix d N le_rfl)) hp0).trans (map_zero _)

end SupportVanishing

/-! ### 3. Concrete Ground Realizations (`r = 3, 5`) and Drop-Empty Sharpness -/

section GroundAndSharpness

private lemma triv_equiv_id {X Y : Scheme.{u}} (f : X ⟶ Y) (h : PUnit) :
    ((1 : PUnit →* Aut X) h).asIso.hom ≫ f = f ≫ ((1 : PUnit →* Aut Y) h).asIso.hom := by
  rw [map_one, map_one]; exact (id_comp f).trans (comp_id f).symm

private lemma prod_spec_mem_range {R : Type} [CommRing R] (φ : R × R →+* R) (ι : R → R × R)
    (e : R × R) (hsec : ∀ r, φ (ι r) = r) (hsplit : ∀ a : R × R, a - ι (φ a) = a * e)
    (hprod : ∀ a b : R, ι (a * b) = ι a * ι b) (hι1 : ι 1 + e = 1)
    (y : Spec (.of (R × R))) (he : e ∈ y.asIdeal) :
    y ∈ Set.range (Spec.map (CommRingCat.ofHom φ)) := by
  have hsurj : Function.Surjective φ := fun r ↦ ⟨ι r, hsec r⟩
  let I : Ideal R := y.asIdeal.map φ
  have hmem : ∀ r : R, r ∈ I → ι r ∈ y.asIdeal := fun r hr ↦ by
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective φ hsurj).mp hr
    have hsub : ι (φ a) = a - a * e := by rw [← hsplit a]; abel
    rw [hsub]
    exact y.asIdeal.sub_mem ha (y.asIdeal.mul_mem_left a he)
  have hIp : I.IsPrime := ⟨fun htop ↦ by
    have h1 := hmem 1 (htop.symm ▸ Submodule.mem_top)
    have h1u : IsUnit ((1 : R × R)) := isUnit_one
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (hι1 ▸ y.asIdeal.add_mem h1 he) h1u),
    fun {a b} hab ↦ by
      rcases y.isPrime.mem_or_mem (hprod a b ▸ hmem (a * b) hab) with ha | hb
      · exact Or.inl (hsec a ▸ Ideal.mem_map_of_mem φ ha)
      · exact Or.inr (hsec b ▸ Ideal.mem_map_of_mem φ hb)⟩
  refine ⟨⟨I, hIp⟩, PrimeSpectrum.ext <| Ideal.ext fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦
    Ideal.mem_map_of_mem φ ha⟩⟩
  have hadd : a = ι (φ a) + a * e := by rw [← hsplit a]; abel
  rw [hadd]
  exact y.asIdeal.add_mem (hmem (φ a) ha) (y.asIdeal.mul_mem_left a he)

private theorem ground_clopen_prod_realization (R : Type) [CommRing R] [Nontrivial R]
    (n : ℕ) (hn1 : 1 < n) (hnR : IsUnit (n : R)) :
    let Y := Spec (.of (R × R))
    let hnY : IsUnit (n : Γ(Y, ⊤)) := by
      have hRR : IsUnit (n : R × R) := by
        rw [Prod.isUnit_iff]; exact ⟨hnR, hnR⟩
      simpa only [map_natCast] using hRR.map (Scheme.ΓSpecIso (.of (R × R))).inv.hom
    ∃ (C : EquivClosedChain PUnit Y 1 2)
      (β : Fin 2 → EquivTateCohom PUnit Y 1 n 0 0),
      equivEvenTateOf PUnit Y 1 n hnY 0 (β 0) ≠ 0 ∧
      equivEvenTateOf PUnit Y 1 n hnY 0 (β 1) ≠ 0 ∧
      (∀ t : Fin 2, equivTatePullbackHom (C.stratumIncl t) (C.stratumIncl_equivariant t) n 0 0
        (β t) = 0) ∧
      ∏ t : Fin 2, equivEvenTateOf PUnit Y 1 n hnY 0 (β t) = 0 := by
  intro Y hnY
  let X₁ := Spec (.of R); let X₂ := Spec (.of R); let Xₑ := Spec (.of PUnit)
  let i₁ : X₁ ⟶ Y := Spec.map (CommRingCat.ofHom (RingHom.fst R R))
  let i₂ : X₂ ⟶ Y := Spec.map (CommRingCat.ofHom (RingHom.snd R R))
  let zHom : R →+* PUnit :=
    { toFun := fun _ ↦ PUnit.unit, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let s₁ : Xₑ ⟶ X₂ := Spec.map (CommRingCat.ofHom zHom)
  have hi₁ : IsClosedImmersion i₁ :=
    IsClosedImmersion.spec_of_surjective _ fun r ↦ ⟨(r, 0), rfl⟩
  have hi₂ : IsClosedImmersion i₂ :=
    IsClosedImmersion.spec_of_surjective _ fun r ↦ ⟨(0, r), rfl⟩
  have hs₁ : IsClosedImmersion s₁ :=
    IsClosedImmersion.spec_of_surjective _ fun _ ↦ ⟨0, rfl⟩
  have heq_empty : IsEmpty Xₑ := ⟨fun p ↦ p.isPrime.ne_top (Subsingleton.elim _ _)⟩
  have hdisj : ∀ y : Y, ¬ (y ∈ Set.range i₁ ∧ y ∈ Set.range i₂) := by
    rintro _ ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
    have h10 : ((1 : R), (0 : R)) ∈ (i₁ p).asIdeal :=
      hq ▸ (show (0 : R) ∈ q.asIdeal from q.asIdeal.zero_mem)
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h10 isUnit_one)
  have hcov : ∀ y : Y, y ∈ Set.range i₁ ∨ y ∈ Set.range i₂ := fun y ↦ by
    have hmul : ((1 : R), (0 : R)) * ((0 : R), (1 : R)) = (0 : R × R) := by ext <;> simp
    rcases y.isPrime.mem_or_mem (hmul.symm ▸ y.asIdeal.zero_mem) with h10 | h01
    · exact Or.inr (prod_spec_mem_range (RingHom.snd R R) (fun r ↦ (0, r)) (1, 0) (fun _ ↦ rfl)
        (fun _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp) (by ext <;> simp) y h10)
    · exact Or.inl (prod_spec_mem_range (RingHom.fst R R) (fun r ↦ (r, 0)) (0, 1) (fun _ ↦ rfl)
        (fun _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp) (by ext <;> simp) y h01)
  have hi_id : IsClosedImmersion (𝟙 Y) := inferInstance
  have hi_s12 : IsClosedImmersion (s₁ ≫ i₂) := inferInstance
  let C : EquivClosedChain PUnit Y 1 2 :=
    { Z := ![Y, X₂, Xₑ]
      ρ := fun _ ↦ 1
      incl := fun k ↦ match k with | ⟨0, _⟩ => 𝟙 Y | ⟨1, _⟩ => i₂ | ⟨2, _⟩ => s₁ ≫ i₂
      closed_incl := fun k ↦ match k with | ⟨0, _⟩ => hi_id | ⟨1, _⟩ => hi₂ | ⟨2, _⟩ => hi_s12
      equiv_incl := fun k h ↦ match k with
        | ⟨0, _⟩ => triv_equiv_id _ h
        | ⟨1, _⟩ => triv_equiv_id _ h
        | ⟨2, _⟩ => triv_equiv_id _ h
      step := fun k ↦ match k with | ⟨0, _⟩ => i₂ | ⟨1, _⟩ => s₁
      closed_step := fun k ↦ match k with | ⟨0, _⟩ => hi₂ | ⟨1, _⟩ => hs₁
      equiv_step := fun k h ↦ match k with
        | ⟨0, _⟩ => triv_equiv_id _ h
        | ⟨1, _⟩ => triv_equiv_id _ h
      step_comp_incl := fun k ↦ match k with | ⟨0, _⟩ => comp_id _ | ⟨1, _⟩ => rfl
      cover_zero := Set.range_id
      empty_last := heq_empty }
  let Λ := ZModULift.{0} n
  let u₁ := equivClosedUnitHom (H := PUnit) (ρZ := 1) (ρY := 1) i₁ (triv_equiv_id i₁) n
  let u₂ := equivClosedUnitHom (H := PUnit) (ρZ := 1) (ρY := 1) i₂ (triv_equiv_id i₂) n
  let φ : 𝟙_ (ModSh PUnit Y 1 Λ) ⟶
      equivClosedUnitSheaf (H := PUnit) (ρZ := 1) (ρY := 1) i₁ (triv_equiv_id i₁) n ⊞
      equivClosedUnitSheaf (H := PUnit) (ρZ := 1) (ρY := 1) i₂ (triv_equiv_id i₂) n :=
    biprod.lift u₁ u₂
  have hφ : IsIso φ := isIso_of_forall_equivStalk PUnit Y 1 Λ φ fun y ↦ by
    have := preservesBinaryBiproducts_of_preservesBinaryProducts (equivStalk PUnit Y 1 Λ y)
    let F₁ := (equivStalk PUnit Y 1 Λ y).obj
      (equivClosedUnitSheaf (H := PUnit) (ρZ := 1) (ρY := 1) i₁ (triv_equiv_id i₁) n)
    let F₂ := (equivStalk PUnit Y 1 Λ y).obj
      (equivClosedUnitSheaf (H := PUnit) (ρZ := 1) (ρY := 1) i₂ (triv_equiv_id i₂) n)
    let eB := (equivStalk PUnit Y 1 Λ y).mapBiprod
      (equivClosedUnitSheaf (H := PUnit) (ρZ := 1) (ρY := 1) i₁ (triv_equiv_id i₁) n)
      (equivClosedUnitSheaf (H := PUnit) (ρZ := 1) (ρY := 1) i₂ (triv_equiv_id i₂) n)
    rcases hcov y with h1 | h2
    · have hu1 := isIso_equivStalk_closedUnitHom_of_mem i₁ (triv_equiv_id i₁) n y h1
      have h0 : IsZero F₂ :=
        isZero_equivStalk_closedPushforward_of_notMem i₂ (triv_equiv_id i₂) n (𝟙_ _) y
          fun h2 ↦ hdisj y ⟨h1, h2⟩
      have hbf : IsIso (biprod.fst : F₁ ⊞ F₂ ⟶ F₁) :=
        ⟨⟨biprod.inl, biprod.hom_ext' _ _ (by rw [biprod.inl_fst_assoc, comp_id])
          (h0.eq_of_src _ _), biprod.inl_fst⟩⟩
      have hfst_eq : eB.hom ≫ biprod.fst = (equivStalk PUnit Y 1 Λ y).map biprod.fst :=
        biprod.lift_fst _ _
      have hfst : IsIso ((equivStalk PUnit Y 1 Λ y).map biprod.fst) :=
        hfst_eq ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ eB.isIso_hom hbf
      have hfc : (equivStalk PUnit Y 1 Λ y).map φ ≫ (equivStalk PUnit Y 1 Λ y).map biprod.fst =
          (equivStalk PUnit Y 1 Λ y).map u₁ :=
        ((equivStalk PUnit Y 1 Λ y).map_comp φ biprod.fst).symm.trans (cA _ (biprod.lift_fst u₁ u₂))
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hfst (hfc.symm ▸ hu1)
    · have hu2 := isIso_equivStalk_closedUnitHom_of_mem i₂ (triv_equiv_id i₂) n y h2
      have h0 : IsZero F₁ :=
        isZero_equivStalk_closedPushforward_of_notMem i₁ (triv_equiv_id i₁) n (𝟙_ _) y
          fun h1 ↦ hdisj y ⟨h1, h2⟩
      have hbs : IsIso (biprod.snd : F₁ ⊞ F₂ ⟶ F₂) :=
        ⟨⟨biprod.inr, biprod.hom_ext' _ _ (h0.eq_of_src _ _)
          (by rw [biprod.inr_snd_assoc, comp_id]), biprod.inr_snd⟩⟩
      have hsnd_eq : eB.hom ≫ biprod.snd = (equivStalk PUnit Y 1 Λ y).map biprod.snd :=
        biprod.lift_snd _ _
      have hsnd : IsIso ((equivStalk PUnit Y 1 Λ y).map biprod.snd) :=
        hsnd_eq ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ eB.isIso_hom hbs
      have hsc : (equivStalk PUnit Y 1 Λ y).map φ ≫ (equivStalk PUnit Y 1 Λ y).map biprod.snd =
          (equivStalk PUnit Y 1 Λ y).map u₂ :=
        ((equivStalk PUnit Y 1 Λ y).map_comp φ biprod.snd).symm.trans (cA _ (biprod.lift_snd u₁ u₂))
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hsnd (hsc.symm ▸ hu2)
  let φIso := @asIso _ _ _ _ φ hφ
  let e₀ : 𝟙_ (ModSh PUnit Y 1 Λ) ⟶ 𝟙_ (ModSh PUnit Y 1 Λ) := u₂ ≫ biprod.inr ≫ φIso.inv
  let e₁ : 𝟙_ (ModSh PUnit Y 1 Λ) ⟶ 𝟙_ (ModSh PUnit Y 1 Λ) := u₁ ≫ biprod.inl ≫ φIso.inv
  let β : Fin 2 → EquivTateCohom PUnit Y 1 n 0 0 := ![Ext.mk₀ e₀, Ext.mk₀ e₁]
  have hvan : ∀ t : Fin 2, equivTatePullbackHom (C.stratumIncl t) (C.stratumIncl_equivariant t) n
      0 0 (β t) = 0 := by
    intro t
    fin_cases t
    · let j₀ := equivOpenComplIncl i₂
      let hj₀ := equivOpenComplIncl_equivariant i₂ (triv_equiv_id i₂)
      let adjJ := equivExtendByZeroAdj j₀ hj₀ Λ
      let pbJ := (EBC j₀ hj₀).sheafPullback (MMod.{0} n) (ETop PUnit Y 1)
        (ETop PUnit (equivOpenComplScheme i₂) (equivOpenComplAction i₂ (triv_equiv_id i₂)))
      have hzero_c : adjJ.counit.app (𝟙_ _) ≫ e₀ = 0 := by
        change (equivOpenClosedUnitShortComplex i₂ (triv_equiv_id i₂) n).f ≫
          (equivOpenClosedUnitShortComplex i₂ (triv_equiv_id i₂) n).g ≫
            (biprod.inr ≫ φIso.inv) = 0
        rw [← assoc, (equivOpenClosedUnitShortComplex i₂ (triv_equiv_id i₂) n).zero, zero_comp]
      have hpbJ : pbJ.map e₀ = 0 := by
        have h1 := cA (adjJ.homEquiv (pbJ.obj (𝟙_ _)) (𝟙_ _)) hzero_c
        rw [adjJ.homEquiv_naturality_right, adjJ.homEquiv_unit, adjJ.right_triangle_components,
          id_comp] at h1
        exact h1.trans (by rw [adjJ.homEquiv_unit, Functor.map_zero, comp_zero])
      have hpb : ((EBC (C.stratumIncl 0) (C.stratumIncl_equivariant 0)).sheafPullback (MMod.{0} n)
          (ETop PUnit Y 1) (ETop PUnit (C.stratum 0) (C.stratumAction 0))).map e₀ = 0 := by
        have hcongr : ∀ (g : equivOpenComplScheme i₂ ⟶ Y) (hg) (_ : g = j₀),
            ((EBC g hg).sheafPullback (MMod.{0} n) (ETop PUnit Y 1)
              (ETop PUnit (equivOpenComplScheme i₂)
                (equivOpenComplAction i₂ (triv_equiv_id i₂)))).map e₀ = 0 := by
          rintro _ _ rfl; exact hpbJ
        exact hcongr (C.stratumIncl 0) (C.stratumIncl_equivariant 0) (comp_id j₀)
      let pb0 := (EBC (C.stratumIncl 0) (C.stratumIncl_equivariant 0)).sheafPullback (MMod.{0} n)
        (ETop PUnit Y 1) (ETop PUnit (C.stratum 0) (C.stratumAction 0))
      change ((Ext.mk₀ (inv (η pb0))).comp ((Ext.mk₀ e₀).mapExactFunctor pb0) (zero_add 0)).comp
        (Ext.mk₀ (η pb0)) (add_zero 0) = 0
      rw [Ext.mapExactFunctor_mk₀, hpb, Ext.mk₀_zero, Ext.comp_zero, Ext.zero_comp]
    · have he₁u₂ : e₁ ≫ u₂ = 0 := hom_ext_of_forall_equivStalk PUnit Y 1 Λ fun y ↦ by
        rw [Functor.map_comp, Functor.map_zero]
        by_cases h2 : y ∈ Set.range i₂
        · have hn1 : y ∉ Set.range i₁ := fun h1 ↦ hdisj y ⟨h1, h2⟩
          have hz1 : IsZero ((equivStalk PUnit Y 1 Λ y).obj
              (equivClosedUnitSheaf (H := PUnit) (ρZ := 1) (ρY := 1) i₁ (triv_equiv_id i₁) n)) :=
            isZero_equivStalk_closedPushforward_of_notMem i₁ (triv_equiv_id i₁) n (𝟙_ _) y hn1
          dsimp only [e₁]
          rw [Functor.map_comp, hz1.eq_of_tgt ((equivStalk PUnit Y 1 Λ y).map u₁) 0,
            zero_comp, zero_comp]
        · exact (isZero_equivStalk_closedPushforward_of_notMem i₂ (triv_equiv_id i₂) n (𝟙_ _) y
            h2).eq_of_tgt _ _
      let hi₂ := triv_equiv_id i₂
      let pb₂ := (EBC i₂ hi₂).sheafPullback (MMod.{0} n) (ETop PUnit Y 1) (ETop PUnit X₂ 1)
      let adj₂ := (EBC i₂ hi₂).sheafAdjunctionContinuous (MMod.{0} n) (ETop PUnit Y 1)
        (ETop PUnit X₂ 1)
      have hpb₂ : pb₂.map e₁ = 0 := by
        have h1 : pb₂.map e₁ ≫ η pb₂ = 0 := (adj₂.homEquiv (𝟙_ _) (𝟙_ _)).injective <| by
          rw [adj₂.homEquiv_naturality_left, adj₂.homEquiv_unit,
            Adjunction.unit_app_unit_comp_map_η (adj := adj₂),
            show adj₂.homEquiv (𝟙_ _) (𝟙_ _) 0 = 0 by
              rw [adj₂.homEquiv_unit, Functor.map_zero, comp_zero]]
          exact he₁u₂
        exact (cancel_mono (η pb₂)).mp (h1.trans (zero_comp).symm)
      let j₁ := equivOpenComplIncl s₁
      let hj₁ := equivOpenComplIncl_equivariant s₁ (triv_equiv_id s₁)
      let pb1 := (EBC (C.stratumIncl 1) (C.stratumIncl_equivariant 1)).sheafPullback (MMod.{0} n)
        (ETop PUnit Y 1) (ETop PUnit (C.stratum 1) (C.stratumAction 1))
      let eC := equivPullbackCompIso j₁ i₂ hj₁ hi₂ (C.stratumIncl_equivariant 1) n
      have hpb : pb1.map e₁ = 0 := by
        have hnat := eC.hom.naturality e₁
        change ((EBC j₁ hj₁).sheafPullback (MMod.{0} n) (ETop PUnit X₂ 1) _).map (pb₂.map e₁) ≫
            eC.hom.app (𝟙_ _) = eC.hom.app (𝟙_ _) ≫ pb1.map e₁ at hnat
        rw [hpb₂, Functor.map_zero, zero_comp] at hnat
        exact (cancel_epi (eC.hom.app (𝟙_ _))).mp (hnat.symm.trans (comp_zero).symm)
      change ((Ext.mk₀ (inv (η pb1))).comp ((Ext.mk₀ e₁).mapExactFunctor pb1) (zero_add 0)).comp
        (Ext.mk₀ (η pb1)) (add_zero 0) = 0
      rw [Ext.mapExactFunctor_mk₀, hpb, Ext.mk₀_zero, Ext.comp_zero, Ext.zero_comp]
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let pR : Spec (.of R) := ⟨m, hm.isPrime⟩
  have hNe : ∀ {F : ModSh PUnit Y 1 Λ} (e : 𝟙_ (ModSh PUnit Y 1 Λ) ⟶ 𝟙_ _)
      (u : 𝟙_ (ModSh PUnit Y 1 Λ) ⟶ F) (y : Y),
      IsIso ((equivStalk PUnit Y 1 Λ y).map u) → (e = 0 → u = 0) →
      equivEvenTateOf PUnit Y 1 n hnY 0 (Ext.mk₀ e) ≠ 0 := by
    intro F e u y _ hu h0
    have he : e = 0 := Ext.addEquiv₀.symm.injective <|
      (DirectSum.of_eq_same 0 (Ext.mk₀ e : EquivEvenTateComp PUnit Y 1 n hnY 0)).symm.trans <|
        (cA (fun z : EquivEvenTateRing .. ↦ z 0) h0).trans (map_zero _).symm
    let Sx := equivStalk PUnit Y 1 Λ y
    have hst0 : Sx.map u = 0 := (cA Sx.map (hu he)).trans (Sx.map_zero _ _)
    have : Fact (1 < n) := ⟨hn1⟩
    have h1 := cH hst0 ((εIso Sx).hom.hom (ULift.up (1 : ZMod n)))
    exact one_ne_zero (cA ULift.down <| (ModuleCat.mono_iff_injective (εIso Sx).hom).mp
      inferInstance <| ((ModuleCat.mono_iff_injective (Sx.map u)).mp inferInstance <|
        h1.trans (map_zero _).symm).trans (map_zero _).symm : (1 : ZMod n) = 0)
  have hβ0ne : equivEvenTateOf PUnit Y 1 n hnY 0 (β 0) ≠ 0 :=
    hNe e₀ u₂ (i₂ pR) (isIso_equivStalk_closedUnitHom_of_mem i₂ (triv_equiv_id i₂) n (i₂ pR)
      (Set.mem_range_self pR)) fun he0 ↦ by
        have h : (u₂ ≫ biprod.inr) ≫ biprod.snd = (e₀ ≫ φ) ≫ biprod.snd :=
          cA (· ≫ biprod.snd) (by
            change u₂ ≫ biprod.inr = (u₂ ≫ biprod.inr ≫ φIso.inv) ≫ φIso.hom
            rw [assoc, assoc, φIso.inv_hom_id, comp_id])
        simpa [he0, assoc] using h
  have hβ1ne : equivEvenTateOf PUnit Y 1 n hnY 0 (β 1) ≠ 0 :=
    hNe e₁ u₁ (i₁ pR) (isIso_equivStalk_closedUnitHom_of_mem i₁ (triv_equiv_id i₁) n (i₁ pR)
      (Set.mem_range_self pR)) fun he1 ↦ by
        have h : (u₁ ≫ biprod.inl) ≫ biprod.fst = (e₁ ≫ φ) ≫ biprod.fst :=
          cA (· ≫ biprod.fst) (by
            change u₁ ≫ biprod.inl = (u₁ ≫ biprod.inl ≫ φIso.inv) ≫ φIso.hom
            rw [assoc, assoc, φIso.inv_hom_id, comp_id])
        simpa [he1, assoc] using h
  exact ⟨C, β, hβ0ne, hβ1ne, hvan, equivSupportVanish_prod C n hnY (fun _ ↦ 0) β hvan⟩

/-- **Ground Realizations (`r = 3` over `(ZMod 7)²` and `r = 5` over `(ZMod 11)²`)**:
nontrivial `N = 2` clopen chains with strictly nonzero classes whose product vanishes by
`equivSupportVanish_prod`. -/
theorem ground_flagSupportVanish_r3_r5 :
    (let R := ZMod 7
     let hnR : IsUnit ((3 : ℕ) : R) := ⟨⟨3, 5, rfl, rfl⟩, rfl⟩
     let Y := Spec (.of (R × R))
     let hnY : IsUnit ((3 : ℕ) : Γ(Y, ⊤)) := by
       have hRR : IsUnit ((3 : ℕ) : R × R) := by rw [Prod.isUnit_iff]; exact ⟨hnR, hnR⟩
       simpa only [map_natCast] using hRR.map (Scheme.ΓSpecIso (.of (R × R))).inv.hom
     ∃ (C : EquivClosedChain PUnit Y 1 2) (β : Fin 2 → EquivTateCohom PUnit Y 1 3 0 0),
       equivEvenTateOf PUnit Y 1 3 hnY 0 (β 0) ≠ 0 ∧
       equivEvenTateOf PUnit Y 1 3 hnY 0 (β 1) ≠ 0 ∧
       (∀ t : Fin 2,
         equivTatePullbackHom (C.stratumIncl t) (C.stratumIncl_equivariant t) 3 0 0 (β t) = 0) ∧
       ∏ t : Fin 2, equivEvenTateOf PUnit Y 1 3 hnY 0 (β t) = 0) ∧
    (let R := ZMod 11
     let hnR : IsUnit ((5 : ℕ) : R) := ⟨⟨5, 9, rfl, rfl⟩, rfl⟩
     let Y := Spec (.of (R × R))
     let hnY : IsUnit ((5 : ℕ) : Γ(Y, ⊤)) := by
       have hRR : IsUnit ((5 : ℕ) : R × R) := by rw [Prod.isUnit_iff]; exact ⟨hnR, hnR⟩
       simpa only [map_natCast] using hRR.map (Scheme.ΓSpecIso (.of (R × R))).inv.hom
     ∃ (C : EquivClosedChain PUnit Y 1 2) (β : Fin 2 → EquivTateCohom PUnit Y 1 5 0 0),
       equivEvenTateOf PUnit Y 1 5 hnY 0 (β 0) ≠ 0 ∧
       equivEvenTateOf PUnit Y 1 5 hnY 0 (β 1) ≠ 0 ∧
       (∀ t : Fin 2,
         equivTatePullbackHom (C.stratumIncl t) (C.stratumIncl_equivariant t) 5 0 0 (β t) = 0) ∧
       ∏ t : Fin 2, equivEvenTateOf PUnit Y 1 5 hnY 0 (β t) = 0) := by
  refine ⟨?_, ?_⟩
  · have : Nontrivial (ZMod 7) := ⟨⟨0, 1, by decide⟩⟩
    exact ground_clopen_prod_realization (ZMod 7) 3 (by decide) ⟨⟨3, 5, rfl, rfl⟩, rfl⟩
  · have : Nontrivial (ZMod 11) := ⟨⟨0, 1, by decide⟩⟩
    exact ground_clopen_prod_realization (ZMod 11) 5 (by decide) ⟨⟨5, 9, rfl, rfl⟩, rfl⟩

/-- **Drop-Empty Sharpness Boundary**: dropping `IsEmpty (Z N)` from `EquivClosedChain` breaks
`equivSupportVanish_prod`: on `Y = Spec (ZMod 7)` (`r = 3`) with `Z_0 = Z_1 = Y`, the stratum
`Z_0 \setminus Z_1` is empty so `1` pulls back to `0` vacuously, yet `∏ = 1 ≠ 0`. -/
theorem sharpness_flagSupportVanish_drop_empty :
    let R := ZMod 7
    let hnR : IsUnit ((3 : ℕ) : R) := ⟨⟨3, 5, rfl, rfl⟩, rfl⟩
    let Y := Spec (.of R)
    let hnY : IsUnit ((3 : ℕ) : Γ(Y, ⊤)) := isUnit_natCast_spec R hnR
    let W := equivOpenComplScheme (𝟙 Y)
    let ι : W ⟶ Y := equivOpenComplIncl (𝟙 Y)
    IsEmpty W ∧
    equivTatePullbackHom (H := PUnit) (ρX := 1) (ρY := 1) ι
      (fun ⟨⟩ ↦ by rw [map_one, map_one]; exact (id_comp _).trans (comp_id _).symm) 3 0 0
      (equivTateOne PUnit Y 1 3) = 0 ∧
    equivEvenTateOf PUnit Y 1 3 hnY 0 (equivTateOne PUnit Y 1 3) ≠ 0 := by
  intro R hnR Y hnY W ι
  have hEmp : IsEmpty W := ⟨fun w ↦ by
    have h1 : ι w ∈ Set.range ι := Set.mem_range_self w
    rw [range_equivOpenComplIncl] at h1
    exact h1 ⟨ι w, rfl⟩⟩
  have hpb0 : equivTatePullbackHom (H := PUnit) (ρX := 1) (ρY := 1) ι
      (fun ⟨⟩ ↦ by rw [map_one, map_one]; exact (id_comp _).trans (comp_id _).symm) 3 0 0
      (equivTateOne PUnit Y 1 3) = 0 := by
    have hZ : IsZero (tateTwistEquivSheaf PUnit W 1 3 0) :=
      isZero_of_forall_equivStalk PUnit W 1 (ZModULift.{0} 3) fun w ↦ hEmp.elim w
    rw [← Ext.comp_mk₀_id (equivTatePullbackHom (H := PUnit) (ρX := 1) (ρY := 1) ι _ 3 0 0
      (equivTateOne PUnit Y 1 3)), hZ.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.comp_zero]
  have hne : equivEvenTateOf PUnit Y 1 3 hnY 0 (equivTateOne PUnit Y 1 3) ≠ 0 := by
    have : Nontrivial R := ⟨⟨0, 1, by decide⟩⟩
    obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    have : Nontrivial (EquivEvenTateRing PUnit Y 1 3 hnY) :=
      nontrivial_equivEvenTateRing_of_nonempty (H := PUnit) (ρ := 1)
        (PrimeSpectrum.mk m hm.isPrime) (by decide) hnY
    exact one_ne_zero
  exact ⟨hEmp, hpb0, hne⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.FlagSupportVanish
