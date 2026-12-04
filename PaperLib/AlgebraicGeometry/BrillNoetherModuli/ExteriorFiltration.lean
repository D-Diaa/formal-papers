module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.KoszulComplex
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

/-!
# Exterior Power Short Exact Sequences

This module develops the exterior-power short exact sequence for extensions by a line bundle:

1. **Exterior power splitting identities**: module-level wedge decomposition for `u + c • s` and
   cyclic-sign movement (`mk_add_smul_eq`, `mk_update_eq_cons`), plus restriction compatibility of
   `exteriorContract`.
2. **Exterior power short exact sequence**: for any short exact sequence `0 → A → B → L → 0`
   with `B` quasicoherent and `L` invertible, the sequence
   `0 → ⋀^{k+1} A → ⋀^{k+1} B → ⋀^k A ⊗ L → 0` is locally split and hence short exact,
   even after tensoring on the left with an arbitrary `𝒪_X`-module `G`.

## Main declarations

* `mk_add_smul_eq`, `mk_update_eq_cons`: module-level wedge splitting and cyclic-sign identities.
* `restrictExteriorPowerIso_comp_exteriorContract`: restriction compatibility of `exteriorContract`.
* `mono_exteriorPower_whiskerRight`, `exteriorContract_comp_cokernel_π_eq_zero`: monicity of
  `(⋀^k f) ▷ L` and vanishing of `exteriorContract S.g k` modulo its image.
* `exteriorPowerQuotSpec`, `exteriorPowerQuot`, `exteriorPowerQuot_comp_whiskerRight`,
  `exteriorPower_map_comp_quot`: the canonical quotient morphism `⋀^{k+1} B ⟶ ⋀^k A ⊗ L` and its
  factorization and composition identities.
* `exteriorPower_shortExact`, `exteriorPower_shortExact_tensorLeft`: short exactness of
  `0 → ⋀^{k+1} A → ⋀^{k+1} B → ⋀^k A ⊗ L → 0` and its left tensor product with any `𝒪_X`-module.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherModuli.ExteriorFiltration

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TopologicalSpace Opposite AlgebraicGeometry Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli.KoszulComplex
open scoped BigOperators TensorProduct

universe u

noncomputable section

/-! ### Section 1: Module-level exterior splitting identities -/

section ModuleSplitting

variable {R : CommRingCat.{u}}

private lemma extPow_mk_update_add {M : ModuleCat.{u} R} {n : ℕ} [DecidableEq (Fin n)]
    (m : Fin n → M) (i : Fin n) (x y : M) :
    ModuleCat.exteriorPower.mk (Function.update m i (x + y)) =
      ModuleCat.exteriorPower.mk (Function.update m i x) +
        ModuleCat.exteriorPower.mk (Function.update m i y) :=
  (ModuleCat.exteriorPower.mk :
    _root_.AlternatingMap R M (M.exteriorPower n) (Fin n)).map_update_add m i x y

private lemma extPow_mk_update_smul {M : ModuleCat.{u} R} {n : ℕ} [DecidableEq (Fin n)]
    (m : Fin n → M) (i : Fin n) (r : R) (x : M) :
    ModuleCat.exteriorPower.mk (Function.update m i (r • x)) =
      r • ModuleCat.exteriorPower.mk (Function.update m i x) :=
  (ModuleCat.exteriorPower.mk :
    _root_.AlternatingMap R M (M.exteriorPower n) (Fin n)).map_update_smul m i r x

/-- Splitting identity for wedges when `b j = u j + c j • s`. -/
lemma mk_add_smul_eq {M : ModuleCat.{u} R} {n : ℕ} (s : M) (u : Fin n → M) (c : Fin n → R) :
    ModuleCat.exteriorPower.mk (fun j ↦ u j + c j • s) =
      ModuleCat.exteriorPower.mk u +
        ∑ i : Fin n, c i • ModuleCat.exteriorPower.mk (Function.update u i s) := by
  let w : ℕ → Fin n → M := fun t j ↦ if j.val < t then u j + c j • s else u j
  have hdrop : ∀ (t : ℕ) (a : Fin n), t ≤ a.val →
      ModuleCat.exteriorPower.mk (Function.update (w t) a s) =
        ModuleCat.exteriorPower.mk (Function.update u a s) := by
    intro t a hta
    induction t with
    | zero =>
      have hw0 : w 0 = u := by funext j; simp [w]
      rw [hw0]
    | succ t ih =>
      let b : Fin n :=
        ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) (le_trans hta (Nat.le_of_lt a.isLt))⟩
      have hba : b ≠ a := fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega
      have hupd : Function.update (w (t + 1)) a s =
          Function.update (Function.update (w t) a s) b (u b + c b • s) := by
        funext j
        by_cases hjb : j = b
        · subst hjb; simp [hba, w, b]
        · by_cases hja : j = a
          · subst hja; simp [hjb]
          · have hjv : j.val ≠ t := fun h ↦ hjb (Fin.ext h)
            simp only [Function.update_of_ne hja, Function.update_of_ne hjb, w]
            have : (j.val < t + 1) ↔ (j.val < t) := by omega
            simp [this]
      have hbase : Function.update (Function.update (w t) a s) b (u b) =
          Function.update (w t) a s := by
        funext j
        by_cases hjb : j = b
        · subst hjb; simp [hba, w, b]
        · simp [hjb]
      have hrep : ModuleCat.exteriorPower.mk
          (Function.update (Function.update (w t) a s) b s) = 0 :=
        ModuleCat.exteriorPower.mk.map_eq_zero_of_eq _ (i := b) (j := a)
          (by simp [hba.symm]) hba
      rw [hupd, extPow_mk_update_add, hbase, extPow_mk_update_smul, hrep, smul_zero, add_zero]
      exact ih (Nat.le_of_succ_le hta)
  have hmain : ∀ t ≤ n,
      ModuleCat.exteriorPower.mk (w t) =
        ModuleCat.exteriorPower.mk u +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < t),
            c i • ModuleCat.exteriorPower.mk (Function.update u i s) := by
    intro t
    induction t with
    | zero => intro _; simp [w]
    | succ t ih =>
      intro ht
      let a : Fin n := ⟨t, ht⟩
      have hupd : w (t + 1) = Function.update (w t) a (u a + c a • s) := by
        funext j
        by_cases hja : j = a
        · subst hja; simp [w, a]
        · have hjv : j.val ≠ t := fun h ↦ hja (Fin.ext h)
          simp only [Function.update_of_ne hja, w]
          have : (j.val < t + 1) ↔ (j.val < t) := by omega
          simp [this]
      have hbase : Function.update (w t) a (u a) = w t := by
        funext j
        by_cases hja : j = a
        · subst hja; simp [w, a]
        · simp [hja]
      rw [hupd, extPow_mk_update_add, hbase, extPow_mk_update_smul, hdrop t a le_rfl,
        ih (Nat.le_of_succ_le ht)]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < t + 1) =
          insert a (Finset.univ.filter (fun i : Fin n ↦ i.val < t)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, a]
        omega
      have hnotmem : a ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < t) := by simp [a]
      rw [hfilt, Finset.sum_insert hnotmem]
      abel
  have hwn : w n = fun j ↦ u j + c j • s := by funext j; simp [w, j.isLt]
  have hfn : Finset.univ.filter (fun i : Fin n ↦ i.val < n) = Finset.univ := by ext i; simp
  simpa [hwn, hfn] using hmain n le_rfl

/-- Moving coordinate `i` to the front of a wedge multiplies by `(-1)^i`. -/
lemma mk_update_eq_cons {M : ModuleCat.{u} R} {k : ℕ} (u : Fin (k + 1) → M) (s : M)
    (i : Fin (k + 1)) :
    ModuleCat.exteriorPower.mk (Function.update u i s) =
      ((-1 : ℤ) ^ (i : ℕ)) • ModuleCat.exteriorPower.mk (Fin.cons s (u ∘ i.succAbove)) := by
  let f : ∀ (t : ℕ), t ≤ i.val → Fin (k + 1) → M := fun t _ j ↦
    if h1 : j.val < t then u ⟨j.val, by omega⟩
    else if h2 : j.val = t then s
    else if h3 : j.val ≤ i.val then u ⟨j.val - 1, by omega⟩
    else u j
  have hf0 : f 0 (Nat.zero_le _) = Fin.cons s (u ∘ i.succAbove) := by
    funext j
    refine Fin.cases ?_ ?_ j
    · simp [f]
    · intro v
      simp only [f, Fin.cons_succ, Function.comp_apply, Fin.succAbove, Fin.lt_def,
        Fin.val_castSucc, Fin.val_succ, Nat.not_lt_zero, ↓reduceDIte, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, Nat.add_sub_cancel]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
  have hfi : f i.val le_rfl = Function.update u i s := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [f]
    · simp only [Function.update_of_ne hji, f]
      have hjv : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
      split_ifs <;> try omega
      all_goals rfl
  have hstep : ∀ (t : ℕ) (ht : t ≤ i.val),
      ModuleCat.exteriorPower.mk (f t ht) =
        ((-1 : ℤ) ^ t) • ModuleCat.exteriorPower.mk (f 0 (Nat.zero_le _)) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      let i₁ : Fin (k + 1) := ⟨t, by omega⟩
      let i₂ : Fin (k + 1) := ⟨t + 1, by omega⟩
      have hne : i₁ ≠ i₂ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
      have hswap : f (t + 1) ht = f t (by omega) ∘ Equiv.swap i₁ i₂ := by
        funext j
        by_cases hj1 : j = i₁
        · subst hj1
          simp only [Function.comp_apply, Equiv.swap_apply_left, f, i₁, i₂]
          split_ifs <;> try omega
          rfl
        · by_cases hj2 : j = i₂
          · subst hj2
            simp only [Function.comp_apply, Equiv.swap_apply_right, f, i₁, i₂]
            split_ifs <;> try omega
            rfl
          · have hj1v : j.val ≠ t := fun h ↦ hj1 (Fin.ext h)
            have hj2v : j.val ≠ t + 1 := fun h ↦ hj2 (Fin.ext h)
            simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hj1 hj2, f]
            split_ifs <;> try omega
            all_goals rfl
      have hmkswap : ModuleCat.exteriorPower.mk (f (t + 1) ht) =
          -ModuleCat.exteriorPower.mk (f t (by omega)) := by
        rw [hswap]
        exact AlternatingMap.map_swap
          (g := (ModuleCat.exteriorPower.mk :
            _root_.AlternatingMap R M (M.exteriorPower (k + 1)) (Fin (k + 1))))
          (v := f t (by omega)) hne
      rw [hmkswap, ih (by omega), pow_succ, mul_neg_one, neg_zsmul]
  rw [← hfi, hstep i.val le_rfl, hf0]

end ModuleSplitting

/-! ### Section 2: Restriction of `exteriorContract` and exterior power short exact sequences -/

section ExteriorPowerSES

variable {X : Scheme.{u}}

private instance restrictFunctor_preservesFiniteColimits' {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] : PreservesFiniteColimits (restrictFunctor f) :=
  have := (restrictAdjunction f).leftAdjoint_preservesColimits
  PreservesColimits.preservesFiniteColimits (restrictFunctor f)

private lemma forget_μ_comp_whiskerRight_app_tmul
    {U : Scheme.{u}} {A B N : U.Modules} (f : A ⟶ B) (W : U.Opensᵒᵖ)
    (a : PresheafOfModulesOfCommRing.obj (R := U.sheaf.obj) A.val W)
    (n : PresheafOfModulesOfCommRing.obj (R := U.sheaf.obj) N.val W) :
    (f ▷ N).val.app W
      ((Functor.LaxMonoidal.μ
        (_root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf U.sheaf)) A N).app W
          (a ⊗ₜ[U.sheaf.obj.obj W] n)) =
    (Functor.LaxMonoidal.μ
      (_root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf U.sheaf)) B N).app W
        ((f.val.app' W a : PresheafOfModulesOfCommRing.obj (R := U.sheaf.obj) B.val W)
          ⊗ₜ[U.sheaf.obj.obj W] n) := by
  let F := _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf U.sheaf)
  have hnat : (F.map f ▷ F.obj N) ≫ Functor.LaxMonoidal.μ F B N =
      Functor.LaxMonoidal.μ F A N ≫ F.map (f ▷ N) := by
    have h0 := Functor.LaxMonoidal.μ_natural F f (𝟙 N)
    have h1 : (F.map f ⊗ₘ F.map (𝟙 N)) = F.map f ▷ F.obj N :=
      (congrArg (F.map f ⊗ₘ ·) (F.map_id N)).trans (tensorHom_id (F.map f) (F.obj N))
    have h2 : f ⊗ₘ 𝟙 N = f ▷ N := tensorHom_id f N
    exact (congrArg (· ≫ Functor.LaxMonoidal.μ F B N) h1.symm).trans
      (h0.trans (congrArg (Functor.LaxMonoidal.μ F A N ≫ F.map ·) h2))
  exact (ConcreteCategory.congr_hom
    (congrArg (fun α : F.obj A ⊗ F.obj N ⟶ F.obj (B ⊗ N) ↦ α.app W) hnat)
    (a ⊗ₜ[U.sheaf.obj.obj W] n)).symm

private lemma forget_μ_rightUnitor (A : X.Modules) :
    let F := _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
    Functor.LaxMonoidal.μ F A (𝟙_ X.Modules) ≫ F.map (ρ_ A).hom = (ρ_ A.val).hom := by
  intro F
  have h := (Functor.LaxMonoidal.right_unitality F A).symm
  have hε : Functor.LaxMonoidal.ε F = 𝟙 _ := TauCeti.SheafOfModules.forget_ε X.sheaf
  have hl : F.obj A ◁ Functor.LaxMonoidal.ε F = 𝟙 _ :=
    (congrArg (F.obj A ◁ ·) hε).trans (whiskerLeft_id (F.obj A) _)
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) hl.symm).trans h)

private lemma forget_rightUnitor_inv_μ (A : X.Modules) :
    let F := _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
    (ρ_ A.val).inv ≫ Functor.LaxMonoidal.μ F A (𝟙_ X.Modules) = F.map (ρ_ A).inv := by
  intro F
  have h1 : (ρ_ A.val).inv ≫ Functor.LaxMonoidal.μ F A (𝟙_ X.Modules) ≫ F.map (ρ_ A).hom =
      𝟙 (F.obj A) :=
    (congrArg ((ρ_ A.val).inv ≫ ·) (forget_μ_rightUnitor A)).trans (ρ_ A.val).inv_hom_id
  have h2 : ((ρ_ A.val).inv ≫ Functor.LaxMonoidal.μ F A (𝟙_ X.Modules) ≫ F.map (ρ_ A).hom) ≫
      F.map (ρ_ A).inv = F.map (ρ_ A).inv :=
    (congrArg (· ≫ F.map (ρ_ A).inv) h1).trans (Category.id_comp _)
  have h3 : F.map (ρ_ A).hom ≫ F.map (ρ_ A).inv = 𝟙 (F.obj (A ⊗ 𝟙_ X.Modules)) :=
    (F.map_comp (ρ_ A).hom (ρ_ A).inv).symm.trans
      ((congrArg F.map (ρ_ A).hom_inv_id).trans (F.map_id (A ⊗ 𝟙_ X.Modules)))
  have hlhs : ((ρ_ A.val).inv ≫ Functor.LaxMonoidal.μ F A (𝟙_ X.Modules) ≫ F.map (ρ_ A).hom) ≫
      F.map (ρ_ A).inv = (ρ_ A.val).inv ≫ Functor.LaxMonoidal.μ F A (𝟙_ X.Modules) :=
    (Category.assoc _ _ _).trans <|
      (congrArg ((ρ_ A.val).inv ≫ ·)
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) h3).trans (Category.comp_id _))))
  exact hlhs.symm.trans h2

/-- `exteriorContract` commutes with restriction along an open immersion. -/
lemma restrictExteriorPowerIso_comp_exteriorContract {U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] {M N : X.Modules} (g : M ⟶ N) (k : ℕ) :
    (restrictExteriorPowerIso j (k + 1)).hom.app M ≫
        (restrictFunctor j).map (exteriorContract g k) =
      exteriorContract ((restrictFunctor j).map g) k ≫
        ((restrictExteriorPowerIso j k).hom.app M ▷ (N.restrict j)) ≫
        Functor.LaxMonoidal.μ (restrictFunctor j)
          ((_root_.SheafOfModules.exteriorPower X.sheaf k).obj M) N := by
  apply TauCeti.SheafOfModules.exteriorPower_hom_ext (k + 1) (M.restrict j)
  intro W m
  refine (congrArg (((restrictFunctor j).map (exteriorContract g k)).val.app W)
    (restrictExteriorPowerIso_hom_app_val_app_mk j (k + 1) M W m)).trans ?_
  refine (exteriorContract_val_app_mk g k (j.opensFunctor.op.obj W) _).trans ?_
  let ψ := ((((restrictExteriorPowerIso j k).hom.app M ▷ (N.restrict j)) ≫
      Functor.LaxMonoidal.μ (restrictFunctor j)
        ((_root_.SheafOfModules.exteriorPower X.sheaf k).obj M) N).val.app W).hom
  refine Eq.trans ?_
    (congrArg ψ (exteriorContract_val_app_mk ((restrictFunctor j).map g) k W m)).symm
  refine Eq.trans ?_ (map_sum ψ _ Finset.univ).symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Eq.trans ?_ (map_zsmul ψ _ _).symm
  congr 1
  let eW : PresheafOfModulesOfCommRing.obj (R := U.sheaf.obj)
      ((_root_.SheafOfModules.exteriorPower U.sheaf k).obj (M.restrict j)).val W :=
    (_root_.SheafOfModules.exteriorPowerIso k (M.restrict j)).inv.val.app W
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf U.sheaf).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := U.sheaf.obj) k).obj
          (M.restrict j).val)).app W
        (ModuleCat.exteriorPower.mk
          (M := PresheafOfModulesOfCommRing.obj (R := U.sheaf.obj) (M.restrict j).val W)
          (m ∘ i.succAbove)))
  let gW : PresheafOfModulesOfCommRing.obj (R := U.sheaf.obj) (N.restrict j).val W :=
    ((restrictFunctor j).map g).val.app' W (m i)
  let AkU : U.Modules := (_root_.SheafOfModules.exteriorPower U.sheaf k).obj (M.restrict j)
  let AkX : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj M
  have hnat := forget_μ_comp_whiskerRight_app_tmul
    (A := AkU) (B := (restrictFunctor j).obj AkX) (N := N.restrict j)
    ((restrictExteriorPowerIso j k).hom.app M) W eW gW
  have hμ := _root_.SheafOfModules.pushforward_μ_app_tmul (restrictRingCatSheafHom j)
    AkX N W (((restrictExteriorPowerIso j k).hom.app M).val.app' W eW) gW
  have hcmp := restrictExteriorPowerIso_hom_app_val_app_mk j k M W (m ∘ i.succAbove)
  refine Eq.trans ?_
    ((congrArg ((Functor.LaxMonoidal.μ (restrictFunctor j) AkX N).val.app W) hnat).trans hμ).symm
  exact congrArg (fun x ↦ (Functor.LaxMonoidal.μ
    (_root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
    AkX N).app (j.opensFunctor.op.obj W)
      ((x : PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) AkX.val (j.opensFunctor.op.obj W))
        ⊗ₜ[X.sheaf.obj.obj (j.opensFunctor.op.obj W)]
        (g.val.app' (j.opensFunctor.op.obj W) (m i) :
          PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) N.val (j.opensFunctor.op.obj W))))
    hcmp.symm

private lemma whiskerRight_restrict_comm {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {A B N : X.Modules} {A' B' : U.Modules}
    (eA : A' ≅ A.restrict j) (eB : B' ≅ B.restrict j) (f : A ⟶ B) (f' : A' ⟶ B')
    (hf : eA.hom ≫ (restrictFunctor j).map f = f' ≫ eB.hom) :
    ((eA ⊗ᵢ Iso.refl ((restrictFunctor j).obj N)) ≪≫
        @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor j) A N)
          (isIso_restrictFunctor_μ j A N)).hom ≫
        (restrictFunctor j).map (f ▷ N) =
      (f' ▷ (restrictFunctor j).obj N) ≫
        ((eB ⊗ᵢ Iso.refl ((restrictFunctor j).obj N)) ≪≫
          @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor j) B N)
            (isIso_restrictFunctor_μ j B N)).hom := by
  simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, asIso_hom, Category.assoc]
  rw [← tensorHom_id, ← Functor.LaxMonoidal.μ_natural (restrictFunctor j) f (𝟙 N),
    CategoryTheory.Functor.map_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, hf]
  simp only [tensorHom_id, comp_whiskerRight_assoc]

private lemma whiskerLeft_restrict_comm' {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (G : X.Modules) {A B : X.Modules} {A' B' : U.Modules}
    (eA : A' ≅ A.restrict j) (eB : B' ≅ B.restrict j) (f : A ⟶ B) (f' : A' ⟶ B')
    (hf : eA.hom ≫ (restrictFunctor j).map f = f' ≫ eB.hom) :
    ((Iso.refl ((restrictFunctor j).obj G) ⊗ᵢ eA) ≪≫
        @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor j) G A)
          (isIso_restrictFunctor_μ j G A)).hom ≫
        (restrictFunctor j).map (G ◁ f) =
      ((restrictFunctor j).obj G ◁ f') ≫
        ((Iso.refl ((restrictFunctor j).obj G) ⊗ᵢ eB) ≪≫
          @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor j) G B)
            (isIso_restrictFunctor_μ j G B)).hom := by
  simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, asIso_hom, Category.assoc]
  rw [← id_tensorHom, ← Functor.LaxMonoidal.μ_natural (restrictFunctor j) (𝟙 G) f,
    CategoryTheory.Functor.map_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, hf]
  simp only [id_tensorHom, whiskerLeft_comp_assoc]

private lemma extPow_f_comp_exteriorContract_eq_zero {S : ShortComplex X.Modules} (k : ℕ) :
    (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map S.f ≫
      exteriorContract S.g k = 0 := by
  apply TauCeti.SheafOfModules.exteriorPower_hom_ext (k + 1) S.X₁
  intro U m
  refine (congrArg ((exteriorContract S.g k).val.app U)
    (_root_.SheafOfModules.exteriorPower_map_val_app_mk (R := X.sheaf) (k + 1) S.f U m)).trans ?_
  refine (exteriorContract_val_app_mk S.g k U _).trans ?_
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let F := _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
  let Ak₂ : _root_.SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf X.sheaf) :=
    (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₂
  let xW : PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) Ak₂.val U :=
    (_root_.SheafOfModules.exteriorPowerIso k S.X₂).inv.val.app U
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) k).obj S.X₂.val)).app U
        (ModuleCat.exteriorPower.mk
          (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U)
          ((fun j ↦ S.f.val.app U (m j)) ∘ i.succAbove)))
  have hfg : S.g.val.app' U (S.f.val.app U (m i)) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun α ↦ α.val.app U) S.zero) (m i)
  refine (congrArg (fun z : PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₃.val U ↦
      ((-1 : ℤ) ^ (i : ℕ)) •
        ((Functor.LaxMonoidal.μ F Ak₂ S.X₃).app U (xW ⊗ₜ[X.sheaf.obj.obj U] z))) hfg).trans ?_
  exact (congrArg (fun t ↦ ((-1 : ℤ) ^ (i : ℕ)) • ((Functor.LaxMonoidal.μ F Ak₂ S.X₃).app U t))
      (TensorProduct.tmul_zero (R := X.sheaf.obj.obj U) _ xW)).trans
    ((congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·) (map_zero _)).trans (smul_zero _))

private lemma split_jMap_eval {S : ShortComplex X.Modules} (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ X.Modules) (k : ℕ) (U : X.Opensᵒᵖ)
    (a : Fin k → PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₁.val U)
    (ℓ : PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₃.val U) :
    let F := _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
    let A : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₁
    let B : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₂
    let s : 𝟙_ X.Modules ⟶ S.X₂ := e.inv ≫ sp.s
    let trivIso : A ⊗ S.X₃ ≅ A := (Iso.refl A ⊗ᵢ e) ≪≫ ρ_ A
    let jMap : A ⊗ S.X₃ ⟶ B :=
      trivIso.hom ≫ (_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f ≫ koszulDiff s k
    let cℓ : X.sheaf.obj.obj U := e.hom.val.app' U ℓ
    jMap.val.app U
      ((Functor.LaxMonoidal.μ F A S.X₃).app U
        (((_root_.SheafOfModules.exteriorPowerIso k S.X₁).inv.val.app U
          (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
            ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) k).obj S.X₁.val)).app U
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₁.val U) a)) :
          PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) A.val U)
          ⊗ₜ[X.sheaf.obj.obj U] ℓ)) =
    cℓ • ((_root_.SheafOfModules.exteriorPowerIso (k + 1) S.X₂).inv.val.app U
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) (k + 1)).obj
          S.X₂.val)).app U
        (ModuleCat.exteriorPower.mk
          (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U)
          (Fin.cons (s.val.app' U (1 : X.sheaf.obj.obj U))
            (fun t ↦ S.f.val.app' U (a t))))) :
        PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) B.val U) := by
  intro F A B s trivIso jMap cℓ
  let xA : PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) A.val U :=
    (_root_.SheafOfModules.exteriorPowerIso k S.X₁).inv.val.app U
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) k).obj S.X₁.val)).app U
        (ModuleCat.exteriorPower.mk
          (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₁.val U) a))
  have hnat := ConcreteCategory.congr_hom
    (congrArg (fun α : F.obj A ⊗ F.obj S.X₃ ⟶ F.obj (A ⊗ 𝟙_ X.Modules) ↦ α.app U)
      (Functor.LaxMonoidal.μ_natural F (𝟙 A) e.hom))
    (xA ⊗ₜ[X.sheaf.obj.obj U] ℓ)
  have hρ := forget_μ_rightUnitor A
  have hρapp := ConcreteCategory.congr_hom
    (congrArg (fun α : F.obj A ⊗ F.obj (𝟙_ X.Modules) ⟶ F.obj A ↦ α.app U) hρ)
    (xA ⊗ₜ[X.sheaf.obj.obj U] (e.hom.val.app' U ℓ))
  have htriv_ev : trivIso.hom.val.app U
      ((Functor.LaxMonoidal.μ F A S.X₃).app U (xA ⊗ₜ[X.sheaf.obj.obj U] ℓ)) =
      cℓ • xA := by
    change ((ρ_ A).hom).val.app U
      (((𝟙 A ⊗ₘ e.hom).val.app U)
        ((Functor.LaxMonoidal.μ F A S.X₃).app U (xA ⊗ₜ ℓ))) = _
    exact (congrArg (((ρ_ A).hom).val.app U) hnat.symm).trans hρapp
  let φ := (((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f ≫
    koszulDiff s k).val.app U).hom
  refine (congrArg φ htriv_ev).trans ((map_smul φ cℓ xA).trans ?_)
  congr 1
  exact (congrArg ((koszulDiff s k).val.app U)
    (_root_.SheafOfModules.exteriorPower_map_val_app_mk (R := X.sheaf) k S.f U a)).trans
    (koszulDiff_val_app_mk s k U _)

private lemma split_jMap_comp_exteriorContract {S : ShortComplex X.Modules}
    (sp : ShortComplex.Splitting S) (e : S.X₃ ≅ 𝟙_ X.Modules) (k : ℕ) :
    let A : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₁
    let B : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₂
    let s : 𝟙_ X.Modules ⟶ S.X₂ := e.inv ≫ sp.s
    let trivIso : A ⊗ S.X₃ ≅ A := (Iso.refl A ⊗ᵢ e) ≪≫ ρ_ A
    let jMap : A ⊗ S.X₃ ⟶ B :=
      trivIso.hom ≫ (_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f ≫ koszulDiff s k
    jMap ≫ exteriorContract S.g k =
      ((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f : A ⟶ _) ▷ S.X₃ := by
  intro A B s trivIso jMap
  let F := _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
  let Ak₂ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₂
  let fk : A ⟶ Ak₂ := (_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f
  have htriv_inv_j : trivIso.inv ≫ jMap = fk ≫ koszulDiff s k :=
    Iso.inv_hom_id_assoc trivIso _
  apply (cancel_epi trivIso.inv).1
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ exteriorContract S.g k) htriv_inv_j).trans ?_)
  apply TauCeti.SheafOfModules.exteriorPower_hom_ext k S.X₁
  intro U a
  let v : Fin (k + 1) → PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U :=
    Fin.cons (s.val.app' U (1 : X.sheaf.obj.obj U)) (fun t ↦ S.f.val.app' U (a t))
  let term (i : Fin (k + 1)) := ((-1 : ℤ) ^ (i : ℕ)) •
    ((Functor.LaxMonoidal.μ F Ak₂ S.X₃).app U
      (((_root_.SheafOfModules.exteriorPowerIso k S.X₂).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) k).obj S.X₂.val)).app U
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U)
            (v ∘ i.succAbove))) :
        PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) Ak₂.val U)
        ⊗ₜ[X.sheaf.obj.obj U] (S.g.val.app' U (v i))))
  have hlhs : (exteriorContract S.g k).val.app U ((koszulDiff s k).val.app U
      (fk.val.app U ((_root_.SheafOfModules.exteriorPowerIso k S.X₁).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) k).obj
            S.X₁.val)).app U
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₁.val U) a))))) =
      ∑ i : Fin (k + 1), term i :=
    (congrArg ((exteriorContract S.g k).val.app U)
      ((congrArg ((koszulDiff s k).val.app U)
        (_root_.SheafOfModules.exteriorPower_map_val_app_mk (R := X.sheaf) k S.f U a)).trans
        (koszulDiff_val_app_mk s k U _))).trans
      (exteriorContract_val_app_mk S.g k U v)
  refine hlhs.trans ?_
  rw [Fin.sum_univ_succ]
  have hrest : ∑ i : Fin k, term i.succ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfg : S.g.val.app' U (v i.succ) = 0 :=
      ConcreteCategory.congr_hom (congrArg (fun α ↦ α.val.app U) S.zero) (a i)
    let xV : PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) Ak₂.val U :=
      (_root_.SheafOfModules.exteriorPowerIso k S.X₂).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) k).obj S.X₂.val)).app U
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U)
            (v ∘ i.succ.succAbove)))
    exact (congrArg (fun z ↦ ((-1 : ℤ) ^ (i.succ : ℕ)) •
        ((Functor.LaxMonoidal.μ F Ak₂ S.X₃).app U (xV ⊗ₜ[X.sheaf.obj.obj U] z))) hfg).trans
      ((congrArg (fun t ↦ ((-1 : ℤ) ^ (i.succ : ℕ)) • ((Functor.LaxMonoidal.μ F Ak₂ S.X₃).app U t))
        (TensorProduct.tmul_zero (R := X.sheaf.obj.obj U) _ xV)).trans
        ((congrArg (((-1 : ℤ) ^ (i.succ : ℕ)) • ·) (map_zero _)).trans (smul_zero _)))
  refine (congrArg (term 0 + ·) hrest).trans ((add_zero (term 0)).trans ?_)
  have hgs : S.g.val.app' U (v 0) = e.inv.val.app' U (1 : X.sheaf.obj.obj U) :=
    ConcreteCategory.congr_hom (congrArg (fun α ↦ α.val.app U) sp.s_g)
      (e.inv.val.app' U (1 : X.sheaf.obj.obj U))
  have hcons : v ∘ Fin.succAbove (0 : Fin (k + 1)) = fun i ↦ S.f.val.app' U (a i) := by
    funext i; simp [v]
  let mkX₂ (w : Fin k → PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U) :
      PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) Ak₂.val U :=
    (_root_.SheafOfModules.exteriorPowerIso k S.X₂).inv.val.app U
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) k).obj S.X₂.val)).app U
        (ModuleCat.exteriorPower.mk
          (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U) w))
  have hterm0 : term 0 = (Functor.LaxMonoidal.μ F Ak₂ S.X₃).app U
      (mkX₂ (fun i ↦ S.f.val.app' U (a i)) ⊗ₜ[X.sheaf.obj.obj U]
        (e.inv.val.app' U (1 : X.sheaf.obj.obj U))) :=
    (one_zsmul _).trans <|
      congrArg ((Functor.LaxMonoidal.μ F Ak₂ S.X₃).app U) <|
        congrArg₂ (· ⊗ₜ[X.sheaf.obj.obj U] ·) (congrArg mkX₂ hcons) hgs
  refine hterm0.trans ?_
  have h1 : trivIso.inv ≫ (fk ▷ S.X₃) = (ρ_ A).inv ≫ (fk ⊗ₘ e.inv) :=
    (congrArg (· ≫ (fk ▷ S.X₃)) (Iso.trans_inv _ _)).trans <|
      (Category.assoc _ _ _).trans <|
        congrArg ((ρ_ A).inv ≫ ·) <|
          (congrArg (· ≫ (fk ▷ S.X₃)) (tensorIso_inv (Iso.refl A) e)).trans <|
            (congrArg ((𝟙 A ⊗ₘ e.inv) ≫ ·) (tensorHom_id fk S.X₃).symm).trans <|
              (tensorHom_comp_tensorHom (𝟙 A) e.inv fk (𝟙 S.X₃)).trans <|
                congrArg₂ (· ⊗ₘ ·) (Category.id_comp fk) (Category.comp_id e.inv)
  let m₁ : A ⟶ A ⊗ 𝟙_ X.Modules := (ρ_ A).inv
  let m₂ : A ⊗ 𝟙_ X.Modules ⟶ Ak₂ ⊗ S.X₃ := fk ⊗ₘ e.inv
  have htriv_comp : F.map (trivIso.inv ≫ (fk ▷ S.X₃)) =
      (ρ_ A.val).inv ≫ (fk.val ⊗ₘ e.inv.val) ≫ Functor.LaxMonoidal.μ F Ak₂ S.X₃ :=
    (congrArg F.map h1).trans <|
      (F.map_comp m₁ m₂).trans <|
        (congrArg (· ≫ F.map m₂) (forget_rightUnitor_inv_μ A).symm).trans <|
          (Category.assoc _ _ _).trans <|
            congrArg ((ρ_ A.val).inv ≫ ·) (Functor.LaxMonoidal.μ_natural F fk e.inv).symm
  let xA : PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) A.val U :=
    (_root_.SheafOfModules.exteriorPowerIso k S.X₁).inv.val.app U
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) k).obj S.X₁.val)).app U
        (ModuleCat.exteriorPower.mk
          (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₁.val U) a))
  have hrid_hom : (ρ_ A.val).hom.app U (xA ⊗ₜ[X.sheaf.obj.obj U] (1 : X.sheaf.obj.obj U)) = xA :=
    one_smul _ xA
  have hrid_inv : (ρ_ A.val).inv.app U xA = xA ⊗ₜ[X.sheaf.obj.obj U] (1 : X.sheaf.obj.obj U) :=
    (congrArg ((ρ_ A.val).inv.app U) hrid_hom.symm).trans
      (ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app U) (ρ_ A.val).hom_inv_id) _)
  have hev := ConcreteCategory.congr_hom
    (congrArg (fun α : F.obj A ⟶ F.obj (Ak₂ ⊗ S.X₃) ↦ α.app U) htriv_comp) xA
  have hev' : ((trivIso.inv ≫ (fk ▷ S.X₃)).val.app U) xA =
      (Functor.LaxMonoidal.μ F Ak₂ S.X₃).app U
        (((fk.val.app' U xA : PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) Ak₂.val U)
          ⊗ₜ[X.sheaf.obj.obj U] (e.inv.val.app' U (1 : X.sheaf.obj.obj U)))) :=
    hev.trans (congrArg (fun t ↦ (Functor.LaxMonoidal.μ F Ak₂ S.X₃).app U
      (((fk.val ⊗ₘ e.inv.val).app U) t)) hrid_inv)
  refine Eq.trans ?_ hev'.symm
  exact congrArg (fun y ↦ (Functor.LaxMonoidal.μ F Ak₂ S.X₃).app U
      ((y : PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) Ak₂.val U)
        ⊗ₜ[X.sheaf.obj.obj U] (e.inv.val.app' U (1 : X.sheaf.obj.obj U))))
    (_root_.SheafOfModules.exteriorPower_map_val_app_mk (R := X.sheaf) k S.f U a).symm

private lemma split_exteriorPower_id {S : ShortComplex X.Modules} (sp : ShortComplex.Splitting S)
    (e : S.X₃ ≅ 𝟙_ X.Modules) (k : ℕ) :
    let A : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₁
    let A₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₁
    let B₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₂
    let s : 𝟙_ X.Modules ⟶ S.X₂ := e.inv ≫ sp.s
    let iMap : A₁ ⟶ B₁ := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map S.f
    let pMap : B₁ ⟶ A₁ := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map sp.r
    let q : B₁ ⟶ A ⊗ S.X₃ :=
      exteriorContract S.g k ≫
        (((_root_.SheafOfModules.exteriorPower X.sheaf k).map sp.r : _ ⟶ A) ▷ S.X₃)
    let trivIso : A ⊗ S.X₃ ≅ A := (Iso.refl A ⊗ᵢ e) ≪≫ ρ_ A
    let jMap : A ⊗ S.X₃ ⟶ B₁ :=
      trivIso.hom ≫ (_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f ≫ koszulDiff s k
    pMap ≫ iMap + q ≫ jMap = 𝟙 B₁ := by
  intro A A₁ B₁ s iMap pMap q trivIso jMap
  let F := _root_.SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)
  apply TauCeti.SheafOfModules.exteriorPower_hom_ext (k + 1) S.X₂
  intro U b
  let u : Fin (k + 1) → PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U :=
    fun j ↦ S.f.val.app' U (sp.r.val.app' U (b j))
  let c : Fin (k + 1) → X.sheaf.obj.obj U :=
    fun j ↦ e.hom.val.app' U (S.g.val.app' U (b j))
  let sU : PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U :=
    s.val.app' U (1 : X.sheaf.obj.obj U)
  have hb_eq : b = fun j ↦ u j + c j • sU := by
    funext j
    have h1 := ConcreteCategory.congr_hom (congrArg (fun α ↦ α.val.app U) sp.id) (b j)
    have h2 : sp.s.val.app' U (S.g.val.app' U (b j)) = c j • sU := by
      have heinv := ConcreteCategory.congr_hom (congrArg (fun α ↦ α.val.app U) e.hom_inv_id)
        (S.g.val.app' U (b j))
      have hsmul : e.inv.val.app' U (c j) = c j • e.inv.val.app' U (1 : X.sheaf.obj.obj U) := by
        have hm := (e.inv.val.app U).hom.map_smul (c j) (1 : X.sheaf.obj.obj U)
        have h1' : (c j • (1 : X.sheaf.obj.obj U)) = c j := by simp
        exact (congrArg (e.inv.val.app' U) h1'.symm).trans hm
      calc sp.s.val.app' U (S.g.val.app' U (b j))
          = sp.s.val.app' U (e.inv.val.app' U (c j)) := congrArg (sp.s.val.app' U) heinv.symm
        _ = sp.s.val.app' U (c j • e.inv.val.app' U (1 : X.sheaf.obj.obj U)) :=
            congrArg (sp.s.val.app' U) hsmul
        _ = c j • sp.s.val.app' U (e.inv.val.app' U (1 : X.sheaf.obj.obj U)) := map_smul _ _ _
        _ = c j • sU := rfl
    exact h1.symm.trans (congrArg (u j + ·) h2)
  let φ₁ := ((_root_.SheafOfModules.exteriorPowerIso (k + 1) S.X₂).inv.val.app U).hom
  let φ₂ := (((PresheafOfModules.sheafificationAdjunction
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
    ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) (k + 1)).obj
      S.X₂.val)).app U).hom
  let xB : PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) B₁.val U :=
    φ₁ (φ₂ (ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U) b))
  have hlhs1 : (pMap ≫ iMap).val.app U xB =
      φ₁ (φ₂ (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U) u)) :=
    (congrArg (iMap.val.app U)
      (_root_.SheafOfModules.exteriorPower_map_val_app_mk (R := X.sheaf) (k + 1) sp.r U b)).trans
      (_root_.SheafOfModules.exteriorPower_map_val_app_mk (R := X.sheaf) (k + 1) S.f U _)
  have hlhs2 : (q ≫ jMap).val.app U xB =
      ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) • (c i •
        (φ₁ (φ₂ (ModuleCat.exteriorPower.mk
          (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U)
          (Fin.cons sU (u ∘ i.succAbove)))) :
          PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) B₁.val U)) := by
    let ψ :=
      (((((_root_.SheafOfModules.exteriorPower X.sheaf k).map sp.r : _ ⟶ A) ▷ S.X₃) ≫
        jMap).val.app U).hom
    refine (congrArg ψ (exteriorContract_val_app_mk S.g k U b)).trans ?_
    refine (map_sum ψ _ Finset.univ).trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (map_zsmul ψ _ _).trans ?_
    congr 1
    let eW : PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj)
        ((_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₂).val U :=
      (_root_.SheafOfModules.exteriorPowerIso k S.X₂).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := X.sheaf.obj) k).obj
            S.X₂.val)).app U
          (ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U)
            (b ∘ i.succAbove)))
    have hnat := forget_μ_comp_whiskerRight_app_tmul
      ((_root_.SheafOfModules.exteriorPower X.sheaf k).map sp.r : _ ⟶ A) U eW
      (S.g.val.app' U (b i))
    have hmap := _root_.SheafOfModules.exteriorPower_map_val_app_mk
      (R := X.sheaf) k sp.r U (b ∘ i.succAbove)
    refine (congrArg (jMap.val.app U) hnat).trans ?_
    refine (congrArg (fun y ↦ jMap.val.app U ((Functor.LaxMonoidal.μ F A S.X₃).app U
        ((y : PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) A.val U)
          ⊗ₜ[X.sheaf.obj.obj U] (S.g.val.app' U (b i))))) hmap).trans ?_
    exact split_jMap_eval sp e k U (fun t ↦ sp.r.val.app' U (b (i.succAbove t)))
      (S.g.val.app' U (b i))
  have hsum : (pMap ≫ iMap + q ≫ jMap).val.app U xB =
      (pMap ≫ iMap).val.app U xB + (q ≫ jMap).val.app U xB := rfl
  have hidB : (_root_.SheafOfModules.Hom.val (𝟙 B₁)).app U xB = xB := rfl
  have hrhs : φ₁ (φ₂ (ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U) b)) =
      φ₁ (φ₂ (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U) u)) +
      ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) • (c i •
        (φ₁ (φ₂ (ModuleCat.exteriorPower.mk
          (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U)
          (Fin.cons sU (u ∘ i.succAbove)))) :
          PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) B₁.val U)) := by
    let g := φ₁.comp φ₂
    have hmk : ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U) b =
        ModuleCat.exteriorPower.mk
          (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U) u +
        ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) • (c i •
          ModuleCat.exteriorPower.mk
            (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U)
            (Fin.cons sU (u ∘ i.succAbove))) := by
      refine (congrArg (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) S.X₂.val U)) hb_eq).trans ?_
      refine (mk_add_smul_eq sU u c).trans (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
      exact (congrArg (c i • ·) (mk_update_eq_cons u sU i)).trans (smul_comm _ _ _)
    exact (congrArg g hmk).trans <|
      (map_add g _ _).trans <|
        congrArg (_ + ·) <|
          (map_sum g _ Finset.univ).trans <|
            Finset.sum_congr rfl fun i _ ↦
              (map_zsmul g _ _).trans <|
                congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·) <|
                  LinearMap.map_smul g
                    (c i : (TauCeti.SheafOfModules.ringCatSheaf X.sheaf).obj.obj U) _
  exact hsum.trans ((congrArg₂ (· + ·) hlhs1 hlhs2).trans (hrhs.symm.trans hidB.symm))

/-- On a scheme where `0 → A → B → L → 0` splits and `L ≅ 𝒪_X`, the exterior power
sequence `0 → ⋀^{k+1} A → ⋀^{k+1} B → ⋀^k A ⊗ L → 0` splits directly via `exteriorContract`
and `koszulDiff`, and `exteriorContract g k` factors through `(⋀^k f) ▷ L`. -/
private lemma split_exteriorPower_local {S : ShortComplex X.Modules}
    (sp : ShortComplex.Splitting S) (e : S.X₃ ≅ 𝟙_ X.Modules) (k : ℕ) :
    let A : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₁
    let A₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₁
    let B₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₂
    let f₁ : A₁ ⟶ B₁ := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map S.f
    let q : B₁ ⟶ A ⊗ S.X₃ :=
      exteriorContract S.g k ≫
        (((_root_.SheafOfModules.exteriorPower X.sheaf k).map sp.r : _ ⟶ A) ▷ S.X₃)
    q ≫ (((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f : A ⟶ _) ▷ S.X₃) =
        exteriorContract S.g k ∧
      Nonempty (ShortComplex.Splitting (ShortComplex.mk f₁ q
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (extPow_f_comp_exteriorContract_eq_zero k)).trans
            zero_comp)))) := by
  intro A A₁ B₁ f₁ q
  let B : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₂
  let s : 𝟙_ X.Modules ⟶ S.X₂ := e.inv ≫ sp.s
  let pMap : B₁ ⟶ A₁ := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map sp.r
  let trivIso : A ⊗ S.X₃ ≅ A := (Iso.refl A ⊗ᵢ e) ≪≫ ρ_ A
  let jMap : A ⊗ S.X₃ ⟶ B₁ :=
    trivIso.hom ≫ (_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f ≫ koszulDiff s k
  let ec : B₁ ⟶ B ⊗ S.X₃ := exteriorContract S.g k
  let fk : A ⟶ B := (_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f
  have hip : f₁ ≫ pMap = 𝟙 A₁ :=
    ((_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map_comp S.f sp.r).symm.trans
      ((congrArg ((_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map) sp.f_r).trans
        ((_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map_id S.X₁))
  have hi_ec : f₁ ≫ ec = 0 := extPow_f_comp_exteriorContract_eq_zero k
  have hj_ec : jMap ≫ ec = fk ▷ S.X₃ := split_jMap_comp_exteriorContract sp e k
  have hjq : jMap ≫ q = 𝟙 (A ⊗ S.X₃) := by
    have hfr : fk ≫
        ((_root_.SheafOfModules.exteriorPower X.sheaf k).map sp.r : B ⟶ A) = 𝟙 A :=
      ((_root_.SheafOfModules.exteriorPower X.sheaf k).map_comp S.f sp.r).symm.trans
        ((congrArg ((_root_.SheafOfModules.exteriorPower X.sheaf k).map) sp.f_r).trans
          ((_root_.SheafOfModules.exteriorPower X.sheaf k).map_id S.X₁))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hj_ec).trans ?_)
    exact (comp_whiskerRight _ _ S.X₃).symm.trans
      ((congrArg (· ▷ S.X₃) hfr).trans (id_whiskerRight A S.X₃))
  have hid : pMap ≫ f₁ + q ≫ jMap = 𝟙 B₁ := split_exteriorPower_id sp e k
  have hfac : q ≫ (fk ▷ S.X₃) = ec := by
    have h1 : q ≫ (fk ▷ S.X₃) = (q ≫ jMap) ≫ ec :=
      (congrArg (q ≫ ·) hj_ec.symm).trans (Category.assoc q jMap _).symm
    have h2 : (pMap ≫ f₁) ≫ ec = 0 :=
      (Category.assoc pMap f₁ ec).trans ((congrArg (pMap ≫ ·) hi_ec).trans comp_zero)
    have h3 : (pMap ≫ f₁ + q ≫ jMap) ≫ ec = (q ≫ jMap) ≫ ec :=
      (Preadditive.add_comp _ _ _ _ _ _).trans ((congrArg (· + _) h2).trans (zero_add _))
    exact h1.trans (h3.symm.trans ((congrArg (· ≫ ec) hid).trans (Category.id_comp ec)))
  exact ⟨hfac, ⟨{ r := pMap, s := jMap, f_r := hip, s_g := hjq, id := hid }⟩⟩

/-- For a short exact sequence `0 → A → B → L → 0` with `B` quasicoherent and `L`
invertible, `(⋀^k f) ▷ L : ⋀^k A ⊗ L ⟶ ⋀^k B ⊗ L` is a monomorphism. -/
lemma mono_exteriorPower_whiskerRight {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (k : ℕ) :
    Mono ((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f ▷ S.X₃) := by
  choose U hU _ _ hsp using exists_affineOpen_splitting hS hL
  have hcov : iSup U = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hU x⟩
  let Ak₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₁
  let Ak₂ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₂
  let φ : Ak₁ ⊗ S.X₃ ⟶ Ak₂ ⊗ S.X₃ :=
    ((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f : Ak₁ ⟶ Ak₂) ▷ S.X₃
  refine (mono_iff_of_iSup_eq_top U hcov φ).2 fun x ↦ ?_
  let sp := (hsp x).some
  let AU₁ : (U x : Scheme).Modules :=
    (_root_.SheafOfModules.exteriorPower (U x : Scheme).sheaf k).obj (S.X₁.restrict (U x).ι)
  let AU₂ : (U x : Scheme).Modules :=
    (_root_.SheafOfModules.exteriorPower (U x : Scheme).sheaf k).obj (S.X₂.restrict (U x).ι)
  let LU : (U x : Scheme).Modules := (restrictFunctor (U x).ι).obj S.X₃
  let fU : AU₁ ⟶ AU₂ :=
    (_root_.SheafOfModules.exteriorPower (U x : Scheme).sheaf k).map
      ((restrictFunctor (U x).ι).map S.f)
  let rU : AU₂ ⟶ AU₁ :=
    (_root_.SheafOfModules.exteriorPower (U x : Scheme).sheaf k).map sp.r
  let e1 : AU₁ ⊗ LU ≅ (restrictFunctor (U x).ι).obj (Ak₁ ⊗ S.X₃) :=
    ((restrictExteriorPowerIso (U x).ι k).app S.X₁ ⊗ᵢ Iso.refl LU) ≪≫
      @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor (U x).ι) Ak₁ S.X₃)
        (isIso_restrictFunctor_μ (U x).ι Ak₁ S.X₃)
  let e2 : AU₂ ⊗ LU ≅ (restrictFunctor (U x).ι).obj (Ak₂ ⊗ S.X₃) :=
    ((restrictExteriorPowerIso (U x).ι k).app S.X₂ ⊗ᵢ Iso.refl LU) ≪≫
      @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor (U x).ι) Ak₂ S.X₃)
        (isIso_restrictFunctor_μ (U x).ι Ak₂ S.X₃)
  have hcomm : e1.hom ≫ (restrictFunctor (U x).ι).map φ = (fU ▷ LU) ≫ e2.hom :=
    whiskerRight_restrict_comm (U x).ι ((restrictExteriorPowerIso (U x).ι k).app S.X₁)
      ((restrictExteriorPowerIso (U x).ι k).app S.X₂)
      ((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f : Ak₁ ⟶ Ak₂) fU
      ((restrictExteriorPowerIso (U x).ι k).hom.naturality S.f).symm
  have hfr : fU ≫ rU = 𝟙 AU₁ :=
    ((_root_.SheafOfModules.exteriorPower (U x : Scheme).sheaf k).map_comp _ _).symm.trans
      ((congrArg _ sp.f_r).trans
        ((_root_.SheafOfModules.exteriorPower (U x : Scheme).sheaf k).map_id _))
  have hsplit : (fU ▷ LU) ≫ (rU ▷ LU) = 𝟙 (AU₁ ⊗ LU) :=
    (comp_whiskerRight fU rU LU).symm.trans
      ((congrArg (· ▷ LU) hfr).trans (id_whiskerRight AU₁ LU))
  let l := e2.inv ≫ (rU ▷ LU) ≫ e1.hom
  have hl : (restrictFunctor (U x).ι).map φ ≫ l = 𝟙 _ := by
    have h0 : (restrictFunctor (U x).ι).map φ = e1.inv ≫ (fU ▷ LU) ≫ e2.hom :=
      (Iso.eq_inv_comp e1).mpr hcomm
    have hm : ((fU ▷ LU) ≫ e2.hom) ≫ l = e1.hom :=
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc e2 _)).trans <|
          (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ e1.hom) hsplit).trans (Category.id_comp _)
    exact (congrArg (· ≫ l) h0).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg (e1.inv ≫ ·) hm).trans (Iso.inv_hom_id e1)
  exact ⟨fun a b hab ↦
    ((Category.comp_id a).symm.trans ((congrArg (a ≫ ·) hl.symm).trans
      (Category.assoc a _ l).symm)).trans <|
    (congrArg (· ≫ l) hab).trans <|
    (Category.assoc b _ l).trans ((congrArg (b ≫ ·) hl).trans (Category.comp_id b))⟩

private lemma restrictExteriorPowerIso_comp_exteriorContract_iso {U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] {M N : X.Modules} (g : M ⟶ N) (k : ℕ) :
    let Ak : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj M
    let B₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj M
    let eB := (restrictExteriorPowerIso j (k + 1)).app M
    let e2 := ((restrictExteriorPowerIso j k).app M ⊗ᵢ Iso.refl ((restrictFunctor j).obj N)) ≪≫
      @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor j) Ak N)
        (isIso_restrictFunctor_μ j Ak N)
    eB.hom ≫ (restrictFunctor j).map (exteriorContract g k : B₁ ⟶ Ak ⊗ N) =
      exteriorContract ((restrictFunctor j).map g) k ≫ e2.hom := by
  intro Ak B₁ eB e2
  have h := restrictExteriorPowerIso_comp_exteriorContract j g k
  have htensor : ((restrictExteriorPowerIso j k).app M ⊗ᵢ
      Iso.refl ((restrictFunctor j).obj N)).hom =
      ((restrictExteriorPowerIso j k).hom.app M ▷ (N.restrict j)) :=
    (tensorIso_hom _ _).trans (tensorHom_id _ _)
  have he2 : e2.hom = ((restrictExteriorPowerIso j k).hom.app M ▷ (N.restrict j)) ≫
      Functor.LaxMonoidal.μ (restrictFunctor j) Ak N :=
    (Iso.trans_hom _ _).trans (congrArg (· ≫ _) htensor)
  exact h.trans ((Category.assoc _ _ _).symm.trans (congrArg (_ ≫ ·) he2.symm))

/-- For a short exact sequence `0 → A → B → L → 0` with `B` quasicoherent and `L` invertible,
`exteriorContract S.g k` vanishes upon composition with the cokernel projection of
`(⋀^k f) ▷ L`. -/
lemma exteriorContract_comp_cokernel_π_eq_zero {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (k : ℕ) :
    exteriorContract S.g k ≫
      cokernel.π ((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f ▷ S.X₃) = 0 := by
  let Ak₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₁
  let Ak₂ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₂
  let B₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₂
  let ι : Ak₁ ⊗ S.X₃ ⟶ Ak₂ ⊗ S.X₃ :=
    ((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f : Ak₁ ⟶ Ak₂) ▷ S.X₃
  let ec : B₁ ⟶ Ak₂ ⊗ S.X₃ := exteriorContract S.g k
  choose U hU _ he hsp using exists_affineOpen_splitting hS hL
  have hcov : iSup U = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hU x⟩
  refine (eq_zero_iff_of_iSup_eq_top U hcov (ec ≫ cokernel.π ι)).2 fun x ↦ ?_
  have hloc := (split_exteriorPower_local (hsp x).some (he x).some k).1
  let BU₁ : (U x : Scheme).Modules :=
    (_root_.SheafOfModules.exteriorPower (U x : Scheme).sheaf (k + 1)).obj (S.X₂.restrict (U x).ι)
  let eB : BU₁ ≅ (restrictFunctor (U x).ι).obj B₁ :=
    (restrictExteriorPowerIso (U x).ι (k + 1)).app S.X₂
  let LU : (U x : Scheme).Modules := (restrictFunctor (U x).ι).obj S.X₃
  let AU₁ : (U x : Scheme).Modules :=
    (_root_.SheafOfModules.exteriorPower (U x : Scheme).sheaf k).obj (S.X₁.restrict (U x).ι)
  let AU₂ : (U x : Scheme).Modules :=
    (_root_.SheafOfModules.exteriorPower (U x : Scheme).sheaf k).obj (S.X₂.restrict (U x).ι)
  let fU : AU₁ ⟶ AU₂ :=
    (_root_.SheafOfModules.exteriorPower (U x : Scheme).sheaf k).map
      ((restrictFunctor (U x).ι).map S.f)
  let e1 : AU₁ ⊗ LU ≅ (restrictFunctor (U x).ι).obj (Ak₁ ⊗ S.X₃) :=
    ((restrictExteriorPowerIso (U x).ι k).app S.X₁ ⊗ᵢ Iso.refl LU) ≪≫
      @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor (U x).ι) Ak₁ S.X₃)
        (isIso_restrictFunctor_μ (U x).ι Ak₁ S.X₃)
  let e2 : AU₂ ⊗ LU ≅ (restrictFunctor (U x).ι).obj (Ak₂ ⊗ S.X₃) :=
    ((restrictExteriorPowerIso (U x).ι k).app S.X₂ ⊗ᵢ Iso.refl LU) ≪≫
      @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor (U x).ι) Ak₂ S.X₃)
        (isIso_restrictFunctor_μ (U x).ι Ak₂ S.X₃)
  have hsq : e1.hom ≫ (restrictFunctor (U x).ι).map ι = (fU ▷ LU) ≫ e2.hom :=
    whiskerRight_restrict_comm (U x).ι ((restrictExteriorPowerIso (U x).ι k).app S.X₁)
      ((restrictExteriorPowerIso (U x).ι k).app S.X₂)
      ((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f : Ak₁ ⟶ Ak₂) fU
      ((restrictExteriorPowerIso (U x).ι k).hom.naturality S.f).symm
  have hcomm : ((fU ▷ LU) ≫ e2.hom) ≫
      (restrictFunctor (U x).ι).map (cokernel.π ι) = 0 :=
    (congrArg (· ≫ _) hsq.symm).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg (e1.hom ≫ ·)
          (((restrictFunctor (U x).ι).map_comp ι (cokernel.π ι)).symm.trans
            ((congrArg (restrictFunctor (U x).ι).map (cokernel.condition ι)).trans
              ((restrictFunctor (U x).ι).map_zero _ _)))).trans comp_zero
  apply (cancel_epi eB.hom).1
  let ecU : BU₁ ⟶ AU₂ ⊗ LU := exteriorContract ((restrictFunctor (U x).ι).map S.g) k
  have hec : eB.hom ≫ (restrictFunctor (U x).ι).map ec = ecU ≫ e2.hom :=
    restrictExteriorPowerIso_comp_exteriorContract_iso (U x).ι S.g k
  have h1 : eB.hom ≫ (restrictFunctor (U x).ι).map (ec ≫ cokernel.π ι) =
      (eB.hom ≫ (restrictFunctor (U x).ι).map ec) ≫
        (restrictFunctor (U x).ι).map (cokernel.π ι) :=
    (congrArg (eB.hom ≫ ·) ((restrictFunctor (U x).ι).map_comp ec (cokernel.π ι))).trans
      (Category.assoc _ _ _).symm
  have h2 : (ecU ≫ e2.hom) ≫ (restrictFunctor (U x).ι).map (cokernel.π ι) = 0 :=
    (congrArg (· ≫ _) (congrArg (· ≫ e2.hom) hloc.symm)).trans <|
      (congrArg (· ≫ _) (Category.assoc _ (fU ▷ LU) e2.hom)).trans <|
        (Category.assoc _ ((fU ▷ LU) ≫ e2.hom) _).trans <|
          (congrArg (_ ≫ ·) hcomm).trans comp_zero
  exact h1.trans ((congrArg (· ≫ _) hec).trans (h2.trans comp_zero.symm))

/-- The canonical quotient morphism `⋀^{k+1} B ⟶ ⋀^k A ⊗ L` bundled with its defining
factorization of `exteriorContract S.g k` through `(⋀^k f) ▷ L`. -/
def exteriorPowerQuotSpec {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (k : ℕ) :
    { q : (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₂ ⟶
        (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₁ ⊗ S.X₃ //
      q ≫ ((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f ▷ S.X₃) =
        exteriorContract S.g k } :=
  let ι := ((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f :
    (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₁ ⟶
      (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₂) ▷ S.X₃
  have : Mono ι := mono_exteriorPower_whiskerRight hS hL k
  KernelFork.IsLimit.lift' (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel ι))
    (exteriorContract S.g k) (exteriorContract_comp_cokernel_π_eq_zero hS hL k)

/-- The canonical quotient morphism `⋀^{k+1} B ⟶ ⋀^k A ⊗ L` for a short exact sequence
`0 → A → B → L → 0` with `B` quasicoherent and `L` invertible. -/
def exteriorPowerQuot {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (k : ℕ) :
    (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₂ ⟶
      (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₁ ⊗ S.X₃ :=
  (exteriorPowerQuotSpec hS hL k).1

/-- The canonical quotient morphism `exteriorPowerQuot hS hL k` followed by `(⋀^k f) ▷ L`
recovers `exteriorContract S.g k`. -/
@[reassoc]
lemma exteriorPowerQuot_comp_whiskerRight {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (k : ℕ) :
    exteriorPowerQuot hS hL k ≫
      ((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f ▷ S.X₃) =
      exteriorContract S.g k :=
  (exteriorPowerQuotSpec hS hL k).2

/-- The exterior power map `⋀^{k+1} f` composes to zero with `exteriorPowerQuot hS hL k`. -/
lemma exteriorPower_map_comp_quot {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (k : ℕ) :
    (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map S.f ≫
      exteriorPowerQuot hS hL k = 0 := by
  let Ak₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₁
  let Ak₂ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₂
  let ι : Ak₁ ⊗ S.X₃ ⟶ Ak₂ ⊗ S.X₃ :=
    ((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f : Ak₁ ⟶ Ak₂) ▷ S.X₃
  have : Mono ι := mono_exteriorPower_whiskerRight hS hL k
  apply (cancel_mono ι).1
  exact (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (exteriorPowerQuot_comp_whiskerRight hS hL k)).trans <|
      (extPow_f_comp_exteriorContract_eq_zero k).trans (zero_comp).symm

/-- The exterior power short complex `0 → ⋀^{k+1} A → ⋀^{k+1} B → ⋀^k A ⊗ L → 0`
in `X.Modules`. -/
private def exteriorPowerShortComplex {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (k : ℕ) : ShortComplex X.Modules :=
  let A₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₁
  let B₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₂
  let C₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₁ ⊗ S.X₃
  ShortComplex.mk
    ((_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map S.f : A₁ ⟶ B₁)
    (exteriorPowerQuot hS hL k : B₁ ⟶ C₁)
    (exteriorPower_map_comp_quot hS hL k)

/-- On any open where `0 → A → B → L → 0` splits with `L ≅ 𝒪_U`, the exterior power
sequence splits. -/
private lemma exteriorPower_locally_split {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (k : ℕ) :
    ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U),
      Nonempty (ShortComplex.Splitting
        ((exteriorPowerShortComplex hS hL k).map (restrictFunctor U.ι))) := by
  intro x
  obtain ⟨U, hx, _, ⟨he⟩, ⟨hsp⟩⟩ := exists_affineOpen_splitting hS hL x
  refine ⟨U, hx, ?_⟩
  obtain ⟨hfac, ⟨hsplit⟩⟩ := split_exteriorPower_local hsp he k
  let Ak₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₁
  let Ak₂ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₂
  let A₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₁
  let B₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₂
  let AUk₁ : (U : Scheme).Modules :=
    (_root_.SheafOfModules.exteriorPower (U : Scheme).sheaf k).obj (S.X₁.restrict U.ι)
  let AUk₂ : (U : Scheme).Modules :=
    (_root_.SheafOfModules.exteriorPower (U : Scheme).sheaf k).obj (S.X₂.restrict U.ι)
  let AU₁ : (U : Scheme).Modules :=
    (_root_.SheafOfModules.exteriorPower (U : Scheme).sheaf (k + 1)).obj (S.X₁.restrict U.ι)
  let BU₁ : (U : Scheme).Modules :=
    (_root_.SheafOfModules.exteriorPower (U : Scheme).sheaf (k + 1)).obj (S.X₂.restrict U.ι)
  let LU : (U : Scheme).Modules := (restrictFunctor U.ι).obj S.X₃
  let e1 : AU₁ ≅ (restrictFunctor U.ι).obj A₁ :=
    (restrictExteriorPowerIso U.ι (k + 1)).app S.X₁
  let e2 : BU₁ ≅ (restrictFunctor U.ι).obj B₁ :=
    (restrictExteriorPowerIso U.ι (k + 1)).app S.X₂
  let e3 : AUk₁ ⊗ LU ≅ (restrictFunctor U.ι).obj (Ak₁ ⊗ S.X₃) :=
    ((restrictExteriorPowerIso U.ι k).app S.X₁ ⊗ᵢ Iso.refl LU) ≪≫
      @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor U.ι) Ak₁ S.X₃)
        (isIso_restrictFunctor_μ U.ι Ak₁ S.X₃)
  let e4 : AUk₂ ⊗ LU ≅ (restrictFunctor U.ι).obj (Ak₂ ⊗ S.X₃) :=
    ((restrictExteriorPowerIso U.ι k).app S.X₂ ⊗ᵢ Iso.refl LU) ≪≫
      @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor U.ι) Ak₂ S.X₃)
        (isIso_restrictFunctor_μ U.ι Ak₂ S.X₃)
  let f₁ : A₁ ⟶ B₁ := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map S.f
  let q₁ : B₁ ⟶ Ak₁ ⊗ S.X₃ := exteriorPowerQuot hS hL k
  let fU₁ : AU₁ ⟶ BU₁ :=
    (_root_.SheafOfModules.exteriorPower (U : Scheme).sheaf (k + 1)).map
      ((restrictFunctor U.ι).map S.f)
  let fUk : AUk₁ ⟶ AUk₂ :=
    (_root_.SheafOfModules.exteriorPower (U : Scheme).sheaf k).map ((restrictFunctor U.ι).map S.f)
  let rUk : AUk₂ ⟶ AUk₁ :=
    (_root_.SheafOfModules.exteriorPower (U : Scheme).sheaf k).map hsp.r
  let qU : BU₁ ⟶ AUk₁ ⊗ LU :=
    exteriorContract ((restrictFunctor U.ι).map S.g) k ≫ (rUk ▷ LU)
  let ι : Ak₁ ⊗ S.X₃ ⟶ Ak₂ ⊗ S.X₃ :=
    ((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f : Ak₁ ⟶ Ak₂) ▷ S.X₃
  have hcomm12 : e1.hom ≫ (restrictFunctor U.ι).map f₁ = fU₁ ≫ e2.hom :=
    ((restrictExteriorPowerIso U.ι (k + 1)).hom.naturality S.f).symm
  have hmono_gl : Mono ι := mono_exteriorPower_whiskerRight hS hL k
  have hmono_loc : Mono ((restrictFunctor U.ι).map ι) := (restrictFunctor U.ι).map_mono ι
  have hsq : e3.hom ≫ (restrictFunctor U.ι).map ι = (fUk ▷ LU) ≫ e4.hom :=
    whiskerRight_restrict_comm U.ι ((restrictExteriorPowerIso U.ι k).app S.X₁)
      ((restrictExteriorPowerIso U.ι k).app S.X₂)
      ((_root_.SheafOfModules.exteriorPower X.sheaf k).map S.f : Ak₁ ⟶ Ak₂) fUk
      ((restrictExteriorPowerIso U.ι k).hom.naturality S.f).symm
  have hcomm23 : e2.hom ≫ (restrictFunctor U.ι).map q₁ = qU ≫ e3.hom := by
    apply (cancel_mono ((restrictFunctor U.ι).map ι)).1
    have hec :
        e2.hom ≫ (restrictFunctor U.ι).map (exteriorContract S.g k : B₁ ⟶ Ak₂ ⊗ S.X₃) =
          exteriorContract ((restrictFunctor U.ι).map S.g) k ≫ e4.hom :=
      restrictExteriorPowerIso_comp_exteriorContract_iso U.ι S.g k
    have hlhs : (e2.hom ≫ (restrictFunctor U.ι).map q₁) ≫ (restrictFunctor U.ι).map ι =
        exteriorContract ((restrictFunctor U.ι).map S.g) k ≫ e4.hom :=
      (Category.assoc _ _ _).trans <|
        (congrArg (e2.hom ≫ ·)
          (((restrictFunctor U.ι).map_comp q₁ ι).symm.trans
            (congrArg (restrictFunctor U.ι).map (exteriorPowerQuot_comp_whiskerRight hS hL k)))
        ).trans hec
    have hrhs : (qU ≫ e3.hom) ≫ (restrictFunctor U.ι).map ι =
        exteriorContract ((restrictFunctor U.ι).map S.g) k ≫ e4.hom :=
      (Category.assoc _ _ _).trans <|
        (congrArg (qU ≫ ·) hsq).trans <|
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e4.hom) hfac)
    exact hlhs.trans hrhs.symm
  have hzeroU : fU₁ ≫ qU = 0 :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (extPow_f_comp_exteriorContract_eq_zero
        (S := S.map (restrictFunctor U.ι)) k)).trans zero_comp)
  let iso : ShortComplex.mk fU₁ qU hzeroU ≅
      (exteriorPowerShortComplex hS hL k).map (restrictFunctor U.ι) :=
    ShortComplex.isoMk e1 e2 e3 hcomm12 hcomm23
  exact ⟨hsplit.ofIso iso⟩

/-- **Exterior power short exact sequence**: for any short exact sequence
`0 → A → B → L → 0` of `𝒪_X`-modules with `B` quasicoherent and `L` invertible, the sequence
`0 → ⋀^{k+1} A → ⋀^{k+1} B → ⋀^k A ⊗ L → 0` is short exact. -/
theorem exteriorPower_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (k : ℕ) :
    (ShortComplex.mk
      ((_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map S.f)
      (exteriorPowerQuot hS hL k)
      (exteriorPower_map_comp_quot hS hL k)).ShortExact := by
  choose U hU hsp using exteriorPower_locally_split hS hL k
  have hcov : iSup U = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hU x⟩
  exact (shortExact_iff_of_iSup_eq_top U hcov (exteriorPowerShortComplex hS hL k)).2 fun x ↦
    (hsp x).some.shortExact

private lemma splitting_tensorLeft {U : Scheme.{u}} (G : U.Modules)
    {T : ShortComplex U.Modules} (sp : ShortComplex.Splitting T) :
    Nonempty (ShortComplex.Splitting (ShortComplex.mk (G ◁ T.f) (G ◁ T.g)
      ((whiskerLeft_comp G T.f T.g).symm.trans ((congrArg (G ◁ ·) T.zero).trans
        (@MonoidalPreadditive.whiskerLeft_zero _ _ _ _
          (TauCeti.SheafOfModules.monoidalPreadditive U.sheaf) G _ _))))) :=
  ⟨{ r := G ◁ sp.r
     s := G ◁ sp.s
     f_r := (whiskerLeft_comp G T.f sp.r).symm.trans
       ((congrArg (G ◁ ·) sp.f_r).trans (whiskerLeft_id G _))
     s_g := (whiskerLeft_comp G sp.s T.g).symm.trans
       ((congrArg (G ◁ ·) sp.s_g).trans (whiskerLeft_id G _))
     id := ((congrArg₂ (· + ·) (whiskerLeft_comp G sp.r T.f).symm
       (whiskerLeft_comp G T.g sp.s).symm).trans
       ((@MonoidalPreadditive.whiskerLeft_add _ _ _ _
         (TauCeti.SheafOfModules.monoidalPreadditive U.sheaf) G _ _ _ _).symm.trans
         (congrArg (G ◁ ·) sp.id))).trans (whiskerLeft_id G _) }⟩

/-- Tensoring the exterior power short exact sequence on the left with any `𝒪_X`-module `G`
preserves short exactness (because the sequence splits locally). -/
theorem exteriorPower_shortExact_tensorLeft {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃)
    (G : X.Modules) (k : ℕ) :
    (ShortComplex.mk
      (G ◁ (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map S.f)
      (G ◁ exteriorPowerQuot hS hL k)
      ((whiskerLeft_comp G _ _).symm.trans
        ((congrArg (G ◁ ·) (exteriorPower_map_comp_quot hS hL k)).trans
          (@MonoidalPreadditive.whiskerLeft_zero _ _ _ _
            (TauCeti.SheafOfModules.monoidalPreadditive X.sheaf) G _ _)))).ShortExact := by
  choose U hU hsp using exteriorPower_locally_split hS hL k
  have hcov : iSup U = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hU x⟩
  let M₁ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₁
  let M₂ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).obj S.X₂
  let M₃ : X.Modules := (_root_.SheafOfModules.exteriorPower X.sheaf k).obj S.X₁ ⊗ S.X₃
  let f₁ : M₁ ⟶ M₂ := (_root_.SheafOfModules.exteriorPower X.sheaf (k + 1)).map S.f
  let q₁ : M₂ ⟶ M₃ := exteriorPowerQuot hS hL k
  let T : ShortComplex X.Modules := ShortComplex.mk (G ◁ f₁) (G ◁ q₁)
    ((whiskerLeft_comp G f₁ q₁).symm.trans
      ((congrArg (G ◁ ·) (exteriorPower_map_comp_quot hS hL k)).trans
        (@MonoidalPreadditive.whiskerLeft_zero _ _ _ _
          (TauCeti.SheafOfModules.monoidalPreadditive X.sheaf) G _ _)))
  refine (shortExact_iff_of_iSup_eq_top U hcov T).2 fun x ↦ ?_
  let sp := (hsp x).some
  let e (M : X.Modules) := (Iso.refl ((restrictFunctor (U x).ι).obj G) ⊗ᵢ
      Iso.refl (M.restrict (U x).ι)) ≪≫
    @asIso _ _ _ _ (Functor.LaxMonoidal.μ (restrictFunctor (U x).ι) G M)
      (isIso_restrictFunctor_μ (U x).ι G M)
  have hcomm1 := whiskerLeft_restrict_comm' (U x).ι G (Iso.refl (M₁.restrict (U x).ι))
    (Iso.refl (M₂.restrict (U x).ι)) f₁ ((restrictFunctor (U x).ι).map f₁)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hcomm2 := whiskerLeft_restrict_comm' (U x).ι G (Iso.refl (M₂.restrict (U x).ι))
    (Iso.refl (M₃.restrict (U x).ι)) q₁ ((restrictFunctor (U x).ι).map q₁)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hsplG := (splitting_tensorLeft ((restrictFunctor (U x).ι).obj G) sp).some
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (e M₁) (e M₂) (e M₃) hcomm1 hcomm2) hsplG.shortExact

end ExteriorPowerSES

end

end AlgebraicGeometry.BrillNoetherModuli.ExteriorFiltration
