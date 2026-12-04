module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.Topology.Category.Profinite.Basic

/-!
# Bounded-Rank Vector-Space Subcategories and Profinite Endomorphism Actions

This module formalizes the bounded-rank object properties on `FGModuleCat 𝔽` over a field
$\mathbb{F}$, canonical coordinate models $\mathbb{F}^d$ and linear retracts, coordinate-inclusion
factorization $\mathbb{F}^n \hookrightarrow \mathbb{F}^{n + 1}$, the bounded-rank restriction
functor on profinite presheaves, evaluation at $\mathbb{F}^d$ into profinite right
$\mathrm{End}(\mathbb{F}^d)$-sets, idempotent fixed-point reconstruction, and the categorical
equivalence between profinite presheaves on vector spaces of dimension at most $d$ and profinite
spaces equipped with a continuous right $\mathrm{End}(\mathbb{F}^d)$-action.

## Main declarations

- `CategoryTheory.fgModuleRankLE`, `CategoryTheory.fgModuleRankLETop`,
  `CategoryTheory.fgModuleFin`, `CategoryTheory.fgModuleFinRankObj`,
  `CategoryTheory.fgModuleFinRetract`: bounded-rank object properties on `FGModuleCat 𝔽`, the
  canonical coordinate model $\mathbb{F}^d$, and explicit `CategoryTheory.Retract` realizations.
- `CategoryTheory.fgModuleFinCastSucc`, `CategoryTheory.fgModuleFinInit`,
  `CategoryTheory.exists_factor_fgModuleFinCastSucc`: coordinate inclusion and projection between
  $\mathbb{F}^n$ and $\mathbb{F}^{n + 1}$ and linear morphism factorization.
- `CategoryTheory.boundedRankRestriction`, `CategoryTheory.boundedRankEvalAction`: restriction of
  profinite presheaves to `(fgModuleRankLE 𝔽 d).FullSubcategory` and evaluation at $\mathbb{F}^d$
  into `Action Profinite (End (fgModuleFin 𝔽 d))ᵐᵒᵖ`.
- `CategoryTheory.boundedRankIdempotent`, `CategoryTheory.boundedRankFixedSpace`,
  `CategoryTheory.boundedRankFromAction`, `CategoryTheory.boundedRankProfiniteActionEquivalence`:
  idempotent fixed-point reconstruction functor and categorical equivalence with profinite right
  $\mathrm{End}(\mathbb{F}^d)$-sets.
-/

@[expose] public section

namespace CategoryTheory

section BoundedRankObjectsAndRetracts

/- Universe `u` parameterizes the ground field `𝔽` and `FGModuleCat.{u} 𝔽`. -/
universe u

variable (𝔽 : Type u) [Field 𝔽]

/-- Object property on `FGModuleCat 𝔽` selecting finite-dimensional vector spaces over $\mathbb{F}$
of dimension at most $d \in \mathbb{N}$. -/
def fgModuleRankLE (d : ℕ) : ObjectProperty (FGModuleCat.{u} 𝔽) :=
  fun V ↦ Module.finrank 𝔽 V.obj ≤ d

/-- Definitional unfolding of `fgModuleRankLE`. -/
lemma fgModuleRankLE_def (d : ℕ) : fgModuleRankLE 𝔽 d = fun V ↦ Module.finrank 𝔽 V.obj ≤ d := rfl

/-- Membership in `fgModuleRankLE 𝔽 d` is having `𝔽`-dimension at most `d`. -/
@[simp, grind =]
lemma fgModuleRankLE_iff (d : ℕ) (V : FGModuleCat.{u} 𝔽) :
    fgModuleRankLE 𝔽 d V ↔ Module.finrank 𝔽 V.obj ≤ d := Iff.rfl

/-- Extended bounded-rank object property on `FGModuleCat 𝔽` for $n \in \mathbb{N}_\infty$,
agreeing with `fgModuleRankLE` for finite $n$ and selecting all objects at $n = \top$. -/
def fgModuleRankLETop (n : ℕ∞) : ObjectProperty (FGModuleCat.{u} 𝔽) :=
  fun V ↦ (Module.finrank 𝔽 V.obj : ℕ∞) ≤ n

/-- Definitional unfolding of `fgModuleRankLETop`. -/
lemma fgModuleRankLETop_def (n : ℕ∞) :
    fgModuleRankLETop 𝔽 n = fun V ↦ (Module.finrank 𝔽 V.obj : ℕ∞) ≤ n := rfl

/-- Membership in `fgModuleRankLETop 𝔽 n` is having `𝔽`-dimension at most `n` in `ℕ∞`. -/
@[simp, grind =]
lemma fgModuleRankLETop_iff (n : ℕ∞) (V : FGModuleCat.{u} 𝔽) :
    fgModuleRankLETop 𝔽 n V ↔ (Module.finrank 𝔽 V.obj : ℕ∞) ≤ n := Iff.rfl

/-- At a finite rank `d : ℕ`, `fgModuleRankLETop 𝔽 d` coincides with `fgModuleRankLE 𝔽 d`. -/
@[simp, grind =]
lemma fgModuleRankLETop_coe (d : ℕ) : fgModuleRankLETop 𝔽 (d : ℕ∞) = fgModuleRankLE 𝔽 d := by
  ext V; simp

/-- At `n = ⊤`, `fgModuleRankLETop 𝔽 ⊤` selects all objects of `FGModuleCat 𝔽`. -/
@[simp, grind =]
lemma fgModuleRankLETop_top : fgModuleRankLETop 𝔽 ⊤ = ⊤ := by ext V; simp

/-- `fgModuleRankLE 𝔽` is monotone in the rank bound. -/
lemma fgModuleRankLE_le_of_le {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    fgModuleRankLE 𝔽 d₁ ≤ fgModuleRankLE 𝔽 d₂ := fun _ hV ↦ hV.trans h

/-- `fgModuleRankLETop 𝔽` is monotone in the extended rank bound. -/
lemma fgModuleRankLETop_le_of_le {n₁ n₂ : ℕ∞} (h : n₁ ≤ n₂) :
    fgModuleRankLETop 𝔽 n₁ ≤ fgModuleRankLETop 𝔽 n₂ := fun _ hV ↦ hV.trans h

/-- Canonical $d$-dimensional coordinate model $\mathbb{F}^d := (\mathrm{Fin}\,d \to \mathbb{F})$
in `FGModuleCat 𝔽`. -/
def fgModuleFin (d : ℕ) : FGModuleCat.{u} 𝔽 := FGModuleCat.of 𝔽 (Fin d → 𝔽)

/-- Definitional unfolding of `fgModuleFin`. -/
lemma fgModuleFin_def (d : ℕ) : fgModuleFin 𝔽 d = FGModuleCat.of 𝔽 (Fin d → 𝔽) := rfl

/-- Underlying carrier type of `fgModuleFin 𝔽 d` is `Fin d → 𝔽`. -/
lemma coe_fgModuleFin (d : ℕ) : (fgModuleFin 𝔽 d : Type u) = (Fin d → 𝔽) := rfl

/-- The `𝔽`-dimension of `fgModuleFin 𝔽 d` is `d`. -/
@[simp]
lemma finrank_fgModuleFin (d : ℕ) : Module.finrank 𝔽 (fgModuleFin 𝔽 d).obj = d :=
  Module.finrank_fin_fun 𝔽

/-- `[Nontrivial]` instance on `fgModuleFin 𝔽 (d + 1)` over any field $\mathbb{F}$. -/
scoped instance instNontrivialFgModuleFinSucc (d : ℕ) : Nontrivial (fgModuleFin 𝔽 (d + 1)) :=
  ⟨⟨0, fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0).symm⟩⟩

/-- `fgModuleFin 𝔽 d` satisfies `fgModuleRankLE 𝔽 d`. -/
lemma fgModuleRankLE_fgModuleFin (d : ℕ) : fgModuleRankLE 𝔽 d (fgModuleFin 𝔽 d) := by simp

/-- Negative `[Nontrivial]` witness: $\mathbb{F}^{d + 1}$ does not satisfy `fgModuleRankLE 𝔽 d`. -/
theorem not_fgModuleRankLE_fgModuleFin_succ (d : ℕ) :
    ¬ fgModuleRankLE 𝔽 d (fgModuleFin 𝔽 (d + 1)) := by
  rw [fgModuleRankLE_iff, finrank_fgModuleFin]; omega

/-- `fgModuleFin 𝔽 d` satisfies `fgModuleRankLETop 𝔽 n` whenever `(d : ℕ∞) ≤ n`. -/
lemma fgModuleRankLETop_fgModuleFin {d : ℕ} {n : ℕ∞} (h : (d : ℕ∞) ≤ n) :
    fgModuleRankLETop 𝔽 n (fgModuleFin 𝔽 d) := by
  rwa [fgModuleRankLETop_iff, finrank_fgModuleFin]

/-- Negative `[Nontrivial]` witness for `fgModuleRankLETop 𝔽 (d : ℕ∞)` at $\mathbb{F}^{d + 1}$. -/
theorem not_fgModuleRankLETop_fgModuleFin_succ (d : ℕ) :
    ¬ fgModuleRankLETop 𝔽 (d : ℕ∞) (fgModuleFin 𝔽 (d + 1)) := by
  rw [fgModuleRankLETop_coe]; exact not_fgModuleRankLE_fgModuleFin_succ 𝔽 d

/-- Canonical object $\mathbb{F}^d$ inside `(fgModuleRankLE 𝔽 d).FullSubcategory`. -/
def fgModuleFinRankObj (d : ℕ) : (fgModuleRankLE 𝔽 d).FullSubcategory :=
  ⟨fgModuleFin 𝔽 d, fgModuleRankLE_fgModuleFin 𝔽 d⟩

/-- Definitional unfolding of `fgModuleFinRankObj`. -/
lemma fgModuleFinRankObj_def (d : ℕ) :
    fgModuleFinRankObj 𝔽 d = ⟨fgModuleFin 𝔽 d, fgModuleRankLE_fgModuleFin 𝔽 d⟩ := rfl

/-- The underlying `FGModuleCat 𝔽` object of `fgModuleFinRankObj 𝔽 d` is `fgModuleFin 𝔽 d`. -/
@[simp, grind =]
lemma fgModuleFinRankObj_obj (d : ℕ) : (fgModuleFinRankObj 𝔽 d).obj = fgModuleFin 𝔽 d := rfl

/-- Explicit `CategoryTheory.Retract` exhibiting $U \in \mathrm{FGModuleCat}\,\mathbb{F}$ as a
retract of `fgModuleFin 𝔽 d` whenever `Module.finrank 𝔽 U.obj ≤ d`; when
`Module.finrank 𝔽 U.obj = d`, its section and retraction are mutually inverse. -/
noncomputable def fgModuleFinRetract {d : ℕ} {U : FGModuleCat.{u} 𝔽}
    (hU : fgModuleRankLE 𝔽 d U) : Retract U (fgModuleFin 𝔽 d) :=
  let k := Module.finrank 𝔽 U.obj
  have hk : k ≤ d := hU
  let e : U.obj ≃ₗ[𝔽] (Fin k → 𝔽) :=
    LinearEquiv.ofFinrankEq U.obj (Fin k → 𝔽) (Module.finrank_fin_fun 𝔽).symm
  let ι_kd : (Fin k → 𝔽) →ₗ[𝔽] (Fin d → 𝔽) :=
    { toFun := fun f i ↦ if hi : i.1 < k then f ⟨i.1, hi⟩ else 0
      map_add' := fun f g ↦ funext fun i ↦ by by_cases hi : i.1 < k <;> simp [hi]
      map_smul' := fun c f ↦ funext fun i ↦ by by_cases hi : i.1 < k <;> simp [hi] }
  let r_kd : (Fin d → 𝔽) →ₗ[𝔽] (Fin k → 𝔽) :=
    { toFun := fun g j ↦ g ⟨j.1, j.2.trans_le hk⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { i := FGModuleCat.ofHom (ι_kd.comp e.toLinearMap)
    r := FGModuleCat.ofHom (e.symm.toLinearMap.comp r_kd)
    retract := by
      ext u; change e.symm (r_kd (ι_kd (e u))) = u
      have hr : r_kd (ι_kd (e u)) = e u := by
        ext j; change (if hi : j.1 < k then e u ⟨j.1, hi⟩ else 0) = e u j; simp [j.2]
      rw [hr, e.symm_apply_apply] }

/-- Definitional unfolding of `fgModuleFinRetract`. -/
lemma fgModuleFinRetract_def {d : ℕ} {U : FGModuleCat.{u} 𝔽} (hU : fgModuleRankLE 𝔽 d U) :
    fgModuleFinRetract 𝔽 hU =
      let k := Module.finrank 𝔽 U.obj
      let e : U.obj ≃ₗ[𝔽] (Fin k → 𝔽) :=
        LinearEquiv.ofFinrankEq U.obj (Fin k → 𝔽) (Module.finrank_fin_fun 𝔽).symm
      { i := (fgModuleFinRetract 𝔽 hU).i
        r := FGModuleCat.ofHom (e.symm.toLinearMap.comp
          { toFun := fun g j ↦ g ⟨j.1, j.2.trans_le hU⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl })
        retract := (fgModuleFinRetract 𝔽 hU).retract } := rfl

/-- When `Module.finrank 𝔽 U.obj = d`, the retraction and section of `fgModuleFinRetract 𝔽 hU`
compose to the identity on `fgModuleFin 𝔽 d`. -/
theorem fgModuleFinRetract_r_comp_i_of_finrank_eq {d : ℕ} {U : FGModuleCat.{u} 𝔽}
    (hU : fgModuleRankLE 𝔽 d U) (heq : Module.finrank 𝔽 U.obj = d) :
    (fgModuleFinRetract 𝔽 hU).r ≫ (fgModuleFinRetract 𝔽 hU).i = 𝟙 (fgModuleFin 𝔽 d) := by
  ext g; apply funext; intro i
  dsimp only [fgModuleFinRetract]
  change (if hi : i.1 < Module.finrank 𝔽 U.obj then _ else 0) = g i
  have hi : i.1 < Module.finrank 𝔽 U.obj := heq ▸ i.2
  simp only [hi, ↓reduceDIte]
  let e := LinearEquiv.ofFinrankEq U.obj (Fin (Module.finrank 𝔽 U.obj) → 𝔽)
    (Module.finrank_fin_fun 𝔽).symm
  change e (e.symm (fun j ↦ g ⟨j.1, _⟩)) ⟨i.1, hi⟩ = g i
  rw [e.apply_symm_apply]

/-- Standard coordinate inclusion $\mathbb{F}^n \hookrightarrow \mathbb{F}^{n + 1}$ appending $0$
in the last coordinate. -/
def fgModuleFinCastSucc (n : ℕ) : fgModuleFin 𝔽 n ⟶ fgModuleFin 𝔽 (n + 1) :=
  FGModuleCat.ofHom
    { toFun := fun (f : Fin n → 𝔽) ↦ Fin.snoc (α := fun _ : Fin (n + 1) ↦ 𝔽) f (0 : 𝔽)
      map_add' := fun f g ↦ funext fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun c f ↦ funext fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }

/-- Definitional unfolding of `fgModuleFinCastSucc`. -/
lemma fgModuleFinCastSucc_def (n : ℕ) :
    fgModuleFinCastSucc 𝔽 n =
      FGModuleCat.ofHom
        { toFun := fun (f : Fin n → 𝔽) ↦ Fin.snoc (α := fun _ : Fin (n + 1) ↦ 𝔽) f (0 : 𝔽)
          map_add' := (fgModuleFinCastSucc 𝔽 n).hom.hom.map_add'
          map_smul' := (fgModuleFinCastSucc 𝔽 n).hom.hom.map_smul' } := rfl

/-- Pointwise evaluation of `fgModuleFinCastSucc 𝔽 n` appends `0` in the final coordinate. -/
@[simp, grind =]
lemma fgModuleFinCastSucc_apply (n : ℕ) (f : fgModuleFin 𝔽 n) :
    (fgModuleFinCastSucc 𝔽 n).hom.hom f = Fin.snoc (α := fun _ : Fin (n + 1) ↦ 𝔽) f (0 : 𝔽) := rfl

/-- Standard coordinate projection $\mathbb{F}^{n + 1} \twoheadrightarrow \mathbb{F}^n$ dropping
the last coordinate. -/
def fgModuleFinInit (n : ℕ) : fgModuleFin 𝔽 (n + 1) ⟶ fgModuleFin 𝔽 n :=
  FGModuleCat.ofHom
    { toFun := Fin.init (α := fun _ : Fin (n + 1) ↦ 𝔽)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Definitional unfolding of `fgModuleFinInit`. -/
lemma fgModuleFinInit_def (n : ℕ) :
    fgModuleFinInit 𝔽 n =
      FGModuleCat.ofHom
        { toFun := Fin.init (α := fun _ : Fin (n + 1) ↦ 𝔽)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl } := rfl

/-- Pointwise evaluation of `fgModuleFinInit 𝔽 n` drops the last coordinate via `Fin.init`. -/
@[simp, grind =]
lemma fgModuleFinInit_apply (n : ℕ) (g : fgModuleFin 𝔽 (n + 1)) :
    (fgModuleFinInit 𝔽 n).hom.hom g = Fin.init (α := fun _ : Fin (n + 1) ↦ 𝔽) g := rfl

/-- `fgModuleFinInit 𝔽 n` is a left inverse to `fgModuleFinCastSucc 𝔽 n` in `FGModuleCat 𝔽`. -/
@[reassoc (attr := simp)]
theorem fgModuleFinCastSucc_comp_init (n : ℕ) :
    fgModuleFinCastSucc 𝔽 n ≫ fgModuleFinInit 𝔽 n = 𝟙 (fgModuleFin 𝔽 n) := by
  ext f; apply funext; intro j
  change Fin.init (α := fun _ : Fin (n + 1) ↦ 𝔽)
    (Fin.snoc (α := fun _ : Fin (n + 1) ↦ 𝔽) f (0 : 𝔽)) j = f j
  rw [Fin.init]
  exact Fin.snoc_castSucc (α := fun _ : Fin (n + 1) ↦ 𝔽) (0 : 𝔽) f j

/-- Every morphism $k : \mathbb{F}^n \to V$ in `FGModuleCat 𝔽` factors across
`fgModuleFinCastSucc 𝔽 n`. -/
theorem exists_factor_fgModuleFinCastSucc {n : ℕ} {V : FGModuleCat.{u} 𝔽}
    (k : fgModuleFin 𝔽 n ⟶ V) :
    ∃ j : fgModuleFin 𝔽 (n + 1) ⟶ V, fgModuleFinCastSucc 𝔽 n ≫ j = k :=
  ⟨fgModuleFinInit 𝔽 n ≫ k, by simp⟩

end BoundedRankObjectsAndRetracts

section BoundedRankActionEquivalence

open CompHausLike Opposite

/- Universe `w` parameterizes profinite spaces independently of the field universe `u`. -/
universe w u

variable (𝔽 : Type u) [Field 𝔽]

/-- Restriction functor on profinite presheaves given by precomposition with the full subcategory
inclusion of `(fgModuleRankLE 𝔽 d).FullSubcategory` into `FGModuleCat 𝔽`. -/
def boundedRankRestriction (d : ℕ) :
    ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤
      (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) :=
  (Functor.whiskeringLeft _ _ _).obj (fgModuleRankLE 𝔽 d).ι.op

/-- Definitional unfolding of `boundedRankRestriction`. -/
lemma boundedRankRestriction_def (d : ℕ) :
    (boundedRankRestriction 𝔽 d : ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) =
      (Functor.whiskeringLeft _ _ _).obj (fgModuleRankLE 𝔽 d).ι.op := rfl

/-- Object evaluation of `(boundedRankRestriction 𝔽 d).obj G` at `op U`. -/
@[simp, grind =]
lemma boundedRankRestriction_obj_obj (d : ℕ) (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    ((boundedRankRestriction 𝔽 d).obj G).obj (op U) = G.obj (op U.obj) := rfl

/-- Morphism evaluation of `(boundedRankRestriction 𝔽 d).obj G` along `f.op`. -/
@[simp, grind =]
lemma boundedRankRestriction_obj_map (d : ℕ) (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w})
    {U₁ U₂ : (fgModuleRankLE 𝔽 d).FullSubcategory} (f : U₁ ⟶ U₂) :
    ((boundedRankRestriction 𝔽 d).obj G).map f.op = G.map f.hom.op := rfl

/-- Component at `op U` of `(boundedRankRestriction 𝔽 d).map η`. -/
@[simp, grind =]
lemma boundedRankRestriction_map_app (d : ℕ) {G₁ G₂ : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}}
    (η : G₁ ⟶ G₂) (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    ((boundedRankRestriction 𝔽 d).map η).app (op U) = η.app (op U.obj) := rfl

/-- Evaluation functor sending a profinite presheaf $S$ on `(fgModuleRankLE 𝔽 d).FullSubcategory`
to $S(\mathbb{F}^d)$ equipped with the right action of $\mathrm{End}(\mathbb{F}^d)$ in
`Action Profinite (End (fgModuleFin 𝔽 d))ᵐᵒᵖ`. -/
def boundedRankEvalAction (d : ℕ) :
    (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) ⥤
      Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ where
  obj S :=
    { V := S.obj (op (fgModuleFinRankObj 𝔽 d))
      ρ :=
        { toFun := fun α ↦ End.of <|
            S.map (ObjectProperty.homMk α.unop.asHom :
              fgModuleFinRankObj 𝔽 d ⟶ fgModuleFinRankObj 𝔽 d).op
          map_one' := by
            ext : 1
            change S.map (𝟙 (fgModuleFinRankObj 𝔽 d)).op = 𝟙 _
            rw [op_id, S.map_id]
          map_mul' := fun α β ↦ by
            ext : 1
            change S.map (ObjectProperty.homMk (α.unop.asHom ≫ β.unop.asHom) :
                fgModuleFinRankObj 𝔽 d ⟶ fgModuleFinRankObj 𝔽 d).op =
              S.map (ObjectProperty.homMk β.unop.asHom :
                fgModuleFinRankObj 𝔽 d ⟶ fgModuleFinRankObj 𝔽 d).op ≫
              S.map (ObjectProperty.homMk α.unop.asHom :
                fgModuleFinRankObj 𝔽 d ⟶ fgModuleFinRankObj 𝔽 d).op
            rw [← S.map_comp, ← op_comp]
            rfl } }
  map η :=
    { hom := η.app (op (fgModuleFinRankObj 𝔽 d))
      comm := fun α ↦ η.naturality
        (ObjectProperty.homMk α.unop.asHom :
          fgModuleFinRankObj 𝔽 d ⟶ fgModuleFinRankObj 𝔽 d).op }

/-- Definitional unfolding of `boundedRankEvalAction`. -/
lemma boundedRankEvalAction_def (d : ℕ) :
    (boundedRankEvalAction 𝔽 d :
      (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) ⥤ _) =
      { obj := (boundedRankEvalAction 𝔽 d).obj
        map := (boundedRankEvalAction 𝔽 d).map } := rfl

/-- The underlying profinite space of `(boundedRankEvalAction 𝔽 d).obj S` is
`S.obj (op (fgModuleFinRankObj 𝔽 d))`. -/
@[grind =]
lemma boundedRankEvalAction_obj_V (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) :
    ((boundedRankEvalAction 𝔽 d).obj S).V = S.obj (op (fgModuleFinRankObj 𝔽 d)) := rfl

/-- Action of `MulOpposite.op α` on `(boundedRankEvalAction 𝔽 d).obj S`. -/
@[simp, grind =]
lemma boundedRankEvalAction_obj_ρ (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) (α : End (fgModuleFin 𝔽 d)) :
    ((boundedRankEvalAction 𝔽 d).obj S).ρ (MulOpposite.op α) =
      End.of (S.map (ObjectProperty.homMk α.asHom :
        fgModuleFinRankObj 𝔽 d ⟶ fgModuleFinRankObj 𝔽 d).op) := rfl

/-- Underlying profinite morphism of `(boundedRankEvalAction 𝔽 d).map η`. -/
@[simp, grind =]
lemma boundedRankEvalAction_map_hom (d : ℕ)
    {S₁ S₂ : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}} (η : S₁ ⟶ S₂) :
    ((boundedRankEvalAction 𝔽 d).map η).hom = η.app (op (fgModuleFinRankObj 𝔽 d)) := rfl

/-- Chosen idempotent $e_U \in \mathrm{End}(\mathbb{F}^d)$ for `U` of rank at most `d`. -/
noncomputable def boundedRankIdempotent {d : ℕ}
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) : End (fgModuleFin 𝔽 d) :=
  End.of ((fgModuleFinRetract 𝔽 U.property).r ≫ (fgModuleFinRetract 𝔽 U.property).i)

/-- Definitional unfolding of `boundedRankIdempotent`. -/
lemma boundedRankIdempotent_def {d : ℕ} (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    boundedRankIdempotent 𝔽 U =
      End.of ((fgModuleFinRetract 𝔽 U.property).r ≫ (fgModuleFinRetract 𝔽 U.property).i) := rfl

/-- Underlying morphism of `boundedRankIdempotent 𝔽 U` in `FGModuleCat 𝔽`. -/
lemma boundedRankIdempotent_asHom {d : ℕ} (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    (boundedRankIdempotent 𝔽 U).asHom =
      (fgModuleFinRetract 𝔽 U.property).r ≫ (fgModuleFinRetract 𝔽 U.property).i := rfl

/-- Categorical idempotence of `(boundedRankIdempotent 𝔽 U).asHom`. -/
@[reassoc (attr := simp)]
lemma boundedRankIdempotent_idem {d : ℕ} (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    (boundedRankIdempotent 𝔽 U).asHom ≫ (boundedRankIdempotent 𝔽 U).asHom =
      (boundedRankIdempotent 𝔽 U).asHom := by
  simp [boundedRankIdempotent_asHom]

/-- Monoid idempotence of `boundedRankIdempotent 𝔽 U` in `End (fgModuleFin 𝔽 d)`. -/
@[simp, grind =]
lemma boundedRankIdempotent_mul_self {d : ℕ} (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    boundedRankIdempotent 𝔽 U * boundedRankIdempotent 𝔽 U = boundedRankIdempotent 𝔽 U := by
  ext : 1; exact boundedRankIdempotent_idem 𝔽 U

/-- For `fgModuleFinRankObj 𝔽 d`, the chosen idempotent `boundedRankIdempotent` is `1`. -/
@[simp, grind =]
lemma boundedRankIdempotent_fgModuleFinRankObj (d : ℕ) :
    boundedRankIdempotent 𝔽 (fgModuleFinRankObj 𝔽 d) = 1 :=
  End.ext (fgModuleFinRetract_r_comp_i_of_finrank_eq 𝔽 _ (finrank_fgModuleFin 𝔽 d))

private lemma action_op_comp {d : ℕ} (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    (α β : fgModuleFin 𝔽 d ⟶ fgModuleFin 𝔽 d) :
    (A.ρ (MulOpposite.op (End.of (α ≫ β)))).asHom =
      (A.ρ (MulOpposite.op (End.of β))).asHom ≫ (A.ρ (MulOpposite.op (End.of α))).asHom :=
  congrArg End.asHom (A.ρ.map_mul (MulOpposite.op (End.of α)) (MulOpposite.op (End.of β)))

/-- Compactness of the closed fixed-point subset of `A.V` under `boundedRankIdempotent 𝔽 U`. -/
instance instCompactSpaceBoundedRankFixedSet {d : ℕ}
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    CompactSpace {x : A.V | (A.ρ (MulOpposite.op (boundedRankIdempotent 𝔽 U))).asHom x = x} :=
  isCompact_iff_compactSpace.mp
    (isClosed_eq (A.ρ (MulOpposite.op (boundedRankIdempotent 𝔽 U))).asHom.hom.hom.continuous
      continuous_id).isCompact

/-- Closed fixed-point subspace $\{ x \in A.V \mid x \cdot e_U = x \}$ in `Profinite`. -/
noncomputable def boundedRankFixedSpace {d : ℕ}
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) : Profinite.{w} :=
  Profinite.of {x : A.V | (A.ρ (MulOpposite.op (boundedRankIdempotent 𝔽 U))).asHom x = x}

/-- Definitional unfolding of `boundedRankFixedSpace`. -/
lemma boundedRankFixedSpace_def {d : ℕ} (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    boundedRankFixedSpace 𝔽 A U =
      Profinite.of {x : A.V | (A.ρ (MulOpposite.op (boundedRankIdempotent 𝔽 U))).asHom x = x} :=
  rfl

/-- Underlying carrier type of `boundedRankFixedSpace 𝔽 A U`. -/
lemma boundedRankFixedSpace_coe {d : ℕ} (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) : (boundedRankFixedSpace 𝔽 A U : Type w) =
      {x : A.V | (A.ρ (MulOpposite.op (boundedRankIdempotent 𝔽 U))).asHom x = x} := rfl

/-- Elements of `boundedRankFixedSpace 𝔽 A U` are fixed by `boundedRankIdempotent 𝔽 U`. -/
@[simp, grind =]
lemma boundedRankFixedSpace_rho_idempotent {d : ℕ}
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) (x : boundedRankFixedSpace 𝔽 A U) :
    (A.ρ (MulOpposite.op (boundedRankIdempotent 𝔽 U))).asHom x.1 = x.1 := x.2

/-- The action of `r_{U₂} ≫ f ≫ i_{U₁}` maps `boundedRankFixedSpace 𝔽 A U₁` into the fixed set
of `boundedRankIdempotent 𝔽 U₂`. -/
lemma mem_boundedRankFixedSpace_map {d : ℕ} (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    {U₁ U₂ : (fgModuleRankLE 𝔽 d).FullSubcategory} (f : U₂ ⟶ U₁)
    (x : boundedRankFixedSpace 𝔽 A U₁) :
    (A.ρ (MulOpposite.op (End.of
        ((fgModuleFinRetract 𝔽 U₂.property).r ≫ f.hom ≫
          (fgModuleFinRetract 𝔽 U₁.property).i)))).asHom x.1 ∈
      {z : A.V | (A.ρ (MulOpposite.op (boundedRankIdempotent 𝔽 U₂))).asHom z = z} := by
  let fTilde : fgModuleFin 𝔽 d ⟶ fgModuleFin 𝔽 d :=
    (fgModuleFinRetract 𝔽 U₂.property).r ≫ f.hom ≫ (fgModuleFinRetract 𝔽 U₁.property).i
  have hcomp : (boundedRankIdempotent 𝔽 U₂).asHom ≫ fTilde = fTilde := by
    simp [boundedRankIdempotent_asHom, fTilde]
  have hmul : (A.ρ (MulOpposite.op (End.of fTilde))).asHom ≫
      (A.ρ (MulOpposite.op (boundedRankIdempotent 𝔽 U₂))).asHom =
      (A.ρ (MulOpposite.op (End.of fTilde))).asHom := by
    change (A.ρ (MulOpposite.op (End.of fTilde))).asHom ≫
      (A.ρ (MulOpposite.op (End.of (boundedRankIdempotent 𝔽 U₂).asHom))).asHom = _
    rw [← action_op_comp, hcomp]
  exact ConcreteCategory.congr_hom hmul x.1

/-- Action-induced continuous map between idempotent fixed-point subspaces along `f : U₂ ⟶ U₁`. -/
noncomputable def boundedRankFixedSpaceMap (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    {U₁ U₂ : (fgModuleRankLE 𝔽 d).FullSubcategory} (f : U₂ ⟶ U₁) :
    boundedRankFixedSpace 𝔽 A U₁ ⟶ boundedRankFixedSpace 𝔽 A U₂ :=
  CompHausLike.ofHom _
    { toFun := fun x ↦
        ⟨(A.ρ (MulOpposite.op (End.of
            ((fgModuleFinRetract 𝔽 U₂.property).r ≫ f.hom ≫
              (fgModuleFinRetract 𝔽 U₁.property).i)))).asHom x.1,
          mem_boundedRankFixedSpace_map 𝔽 A f x⟩
      continuous_toFun := Continuous.subtype_mk
        ((A.ρ _).asHom.hom.hom.continuous.comp continuous_subtype_val) _ }

/-- Definitional unfolding of `boundedRankFixedSpaceMap`. -/
lemma boundedRankFixedSpaceMap_def (d : ℕ) (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    {U₁ U₂ : (fgModuleRankLE 𝔽 d).FullSubcategory} (f : U₂ ⟶ U₁) :
    boundedRankFixedSpaceMap 𝔽 d A f =
      CompHausLike.ofHom _
        { toFun := fun x ↦
            ⟨(A.ρ (MulOpposite.op (End.of
                ((fgModuleFinRetract 𝔽 U₂.property).r ≫ f.hom ≫
                  (fgModuleFinRetract 𝔽 U₁.property).i)))).asHom x.1,
              mem_boundedRankFixedSpace_map 𝔽 A f x⟩
          continuous_toFun := Continuous.subtype_mk
            ((A.ρ _).asHom.hom.hom.continuous.comp continuous_subtype_val) _ } := rfl

/-- Underlying value in `A.V` of `boundedRankFixedSpaceMap 𝔽 d A f x`. -/
@[simp, grind =]
lemma boundedRankFixedSpaceMap_coe (d : ℕ) (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    {U₁ U₂ : (fgModuleRankLE 𝔽 d).FullSubcategory} (f : U₂ ⟶ U₁)
    (x : boundedRankFixedSpace 𝔽 A U₁) :
    ((boundedRankFixedSpaceMap 𝔽 d A f x).1 : A.V) =
      (A.ρ (MulOpposite.op (End.of
        ((fgModuleFinRetract 𝔽 U₂.property).r ≫ f.hom ≫
          (fgModuleFinRetract 𝔽 U₁.property).i)))).asHom x.1 := rfl

/-- Underlying profinite presheaf on `(fgModuleRankLE 𝔽 d).FullSubcategory` reconstructed from a
profinite right $\mathrm{End}(\mathbb{F}^d)$-set via idempotent fixed-point subspaces. -/
noncomputable def boundedRankFromActionObj (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :
    ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w} where
  obj U := boundedRankFixedSpace 𝔽 A (unop U)
  map f := boundedRankFixedSpaceMap 𝔽 d A f.unop
  map_id U := by
    ext x; apply Subtype.ext; rw [boundedRankFixedSpaceMap_coe]
    have hid : End.of ((fgModuleFinRetract 𝔽 (unop U).property).r ≫ (𝟙 U).unop.hom ≫
        (fgModuleFinRetract 𝔽 (unop U).property).i) = boundedRankIdempotent 𝔽 (unop U) := by
      simp [boundedRankIdempotent_def]
    exact (congrArg (fun α ↦ (A.ρ (MulOpposite.op α)).asHom x.1) hid).trans x.2
  map_comp {U₁ U₂ U₃} f₁ f₂ := by
    ext x; apply Subtype.ext
    let α₁ : fgModuleFin 𝔽 d ⟶ fgModuleFin 𝔽 d :=
      (fgModuleFinRetract 𝔽 (unop U₂).property).r ≫ f₁.unop.hom ≫
        (fgModuleFinRetract 𝔽 (unop U₁).property).i
    let α₂ : fgModuleFin 𝔽 d ⟶ fgModuleFin 𝔽 d :=
      (fgModuleFinRetract 𝔽 (unop U₃).property).r ≫ f₂.unop.hom ≫
        (fgModuleFinRetract 𝔽 (unop U₂).property).i
    let α₁₂ : fgModuleFin 𝔽 d ⟶ fgModuleFin 𝔽 d :=
      (fgModuleFinRetract 𝔽 (unop U₃).property).r ≫ (f₁ ≫ f₂).unop.hom ≫
        (fgModuleFinRetract 𝔽 (unop U₁).property).i
    have hα : α₂ ≫ α₁ = α₁₂ := by simp [α₁, α₂, α₁₂]
    have hm := action_op_comp 𝔽 A α₂ α₁
    rw [hα] at hm
    exact ConcreteCategory.congr_hom hm x.1

/-- Definitional unfolding of `boundedRankFromActionObj`. -/
lemma boundedRankFromActionObj_def (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :
    boundedRankFromActionObj 𝔽 d A =
      { obj := fun U ↦ boundedRankFixedSpace 𝔽 A (unop U)
        map := fun f ↦ boundedRankFixedSpaceMap 𝔽 d A f.unop
        map_id := (boundedRankFromActionObj 𝔽 d A).map_id
        map_comp := (boundedRankFromActionObj 𝔽 d A).map_comp } := rfl

/-- Object evaluation of `boundedRankFromActionObj 𝔽 d A` at `U`. -/
@[simp, grind =]
lemma boundedRankFromActionObj_obj (d : ℕ) (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    (U : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    (boundedRankFromActionObj 𝔽 d A).obj U = boundedRankFixedSpace 𝔽 A (unop U) := rfl

/-- Morphism evaluation of `boundedRankFromActionObj 𝔽 d A` along `f : U₁ ⟶ U₂`. -/
@[simp, grind =]
lemma boundedRankFromActionObj_map (d : ℕ) (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    {U₁ U₂ : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ} (f : U₁ ⟶ U₂) :
    (boundedRankFromActionObj 𝔽 d A).map f = boundedRankFixedSpaceMap 𝔽 d A f.unop := rfl

/-- An equivariant morphism `ψ : A₁ ⟶ A₂` preserves the fixed set of `boundedRankIdempotent 𝔽 U`. -/
lemma mem_boundedRankFixedSpace_hom {d : ℕ}
    {A₁ A₂ : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂)
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) (x : boundedRankFixedSpace 𝔽 A₁ U) :
    ψ.hom x.1 ∈
      {z : A₂.V | (A₂.ρ (MulOpposite.op (boundedRankIdempotent 𝔽 U))).asHom z = z} := by
  have hc := ConcreteCategory.congr_hom
    (ψ.comm (MulOpposite.op (boundedRankIdempotent 𝔽 U))).symm x.1
  exact hc.trans (congrArg ψ.hom x.2)

/-- Component morphism on fixed-point subspaces induced by an equivariant map `ψ : A₁ ⟶ A₂`. -/
noncomputable def boundedRankFromActionMapApp (d : ℕ)
    {A₁ A₂ : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂)
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    boundedRankFixedSpace 𝔽 A₁ U ⟶ boundedRankFixedSpace 𝔽 A₂ U :=
  CompHausLike.ofHom _
    { toFun := fun x ↦ ⟨ψ.hom x.1, mem_boundedRankFixedSpace_hom 𝔽 ψ U x⟩
      continuous_toFun := Continuous.subtype_mk
        (ψ.hom.hom.hom.continuous.comp continuous_subtype_val) _ }

/-- Definitional unfolding of `boundedRankFromActionMapApp`. -/
lemma boundedRankFromActionMapApp_def (d : ℕ)
    {A₁ A₂ : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂)
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    boundedRankFromActionMapApp 𝔽 d ψ U =
      CompHausLike.ofHom _
        { toFun := fun x ↦ ⟨ψ.hom x.1, mem_boundedRankFixedSpace_hom 𝔽 ψ U x⟩
          continuous_toFun := Continuous.subtype_mk
            (ψ.hom.hom.hom.continuous.comp continuous_subtype_val) _ } := rfl

/-- Underlying value in `A₂.V` of `boundedRankFromActionMapApp 𝔽 d ψ U x`. -/
@[simp, grind =]
lemma boundedRankFromActionMapApp_coe (d : ℕ)
    {A₁ A₂ : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂)
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) (x : boundedRankFixedSpace 𝔽 A₁ U) :
    ((boundedRankFromActionMapApp 𝔽 d ψ U x).1 : A₂.V) = ψ.hom x.1 := rfl

/-- Induced natural transformation between reconstructed bounded-rank profinite presheaves. -/
noncomputable def boundedRankFromActionMap (d : ℕ)
    {A₁ A₂ : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂) :
    boundedRankFromActionObj 𝔽 d A₁ ⟶ boundedRankFromActionObj 𝔽 d A₂ where
  app U := boundedRankFromActionMapApp 𝔽 d ψ (unop U)
  naturality {U₁ U₂} f := by
    ext x; apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (ψ.comm (MulOpposite.op (End.of
        ((fgModuleFinRetract 𝔽 (unop U₂).property).r ≫ f.unop.hom ≫
          (fgModuleFinRetract 𝔽 (unop U₁).property).i)))) x.1

/-- Definitional unfolding of `boundedRankFromActionMap`. -/
lemma boundedRankFromActionMap_def (d : ℕ)
    {A₁ A₂ : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂) :
    boundedRankFromActionMap 𝔽 d ψ =
      { app := fun U ↦ boundedRankFromActionMapApp 𝔽 d ψ (unop U)
        naturality := (boundedRankFromActionMap 𝔽 d ψ).naturality } := rfl

/-- Component at `U` of `boundedRankFromActionMap 𝔽 d ψ`. -/
@[simp, grind =]
lemma boundedRankFromActionMap_app (d : ℕ)
    {A₁ A₂ : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂)
    (U : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    (boundedRankFromActionMap 𝔽 d ψ).app U = boundedRankFromActionMapApp 𝔽 d ψ (unop U) := rfl

/-- Quasi-inverse functor reconstructing a profinite presheaf on
`(fgModuleRankLE 𝔽 d).FullSubcategory` from a profinite right $\mathrm{End}(\mathbb{F}^d)$-set
via idempotent fixed-point subspaces. -/
noncomputable def boundedRankFromAction (d : ℕ) :
    Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ ⥤
      (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) where
  obj A := boundedRankFromActionObj 𝔽 d A
  map ψ := boundedRankFromActionMap 𝔽 d ψ
  map_id _ := by ext _ x; exact Subtype.ext rfl
  map_comp _ _ := by ext _ x; exact Subtype.ext rfl

/-- Definitional unfolding of `boundedRankFromAction`. -/
lemma boundedRankFromAction_def (d : ℕ) :
    (boundedRankFromAction 𝔽 d : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ ⥤ _) =
      { obj := fun A ↦ boundedRankFromActionObj 𝔽 d A
        map := fun ψ ↦ boundedRankFromActionMap 𝔽 d ψ
        map_id := (boundedRankFromAction 𝔽 d).map_id
        map_comp := (boundedRankFromAction 𝔽 d).map_comp } := rfl

/-- Object evaluation of `(boundedRankFromAction 𝔽 d).obj A` at `U`. -/
@[simp, grind =]
lemma boundedRankFromAction_obj_obj (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    (U : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    ((boundedRankFromAction 𝔽 d).obj A).obj U = boundedRankFixedSpace 𝔽 A (unop U) := rfl

/-- Morphism evaluation of `(boundedRankFromAction 𝔽 d).obj A` along `f : U₁ ⟶ U₂`. -/
@[simp, grind =]
lemma boundedRankFromAction_obj_map (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    {U₁ U₂ : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ} (f : U₁ ⟶ U₂) :
    ((boundedRankFromAction 𝔽 d).obj A).map f = boundedRankFixedSpaceMap 𝔽 d A f.unop := rfl

/-- Component at `U` of `(boundedRankFromAction 𝔽 d).map ψ`. -/
@[simp, grind =]
lemma boundedRankFromAction_map_app (d : ℕ)
    {A₁ A₂ : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ} (ψ : A₁ ⟶ A₂)
    (U : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    ((boundedRankFromAction 𝔽 d).map ψ).app U = boundedRankFromActionMapApp 𝔽 d ψ (unop U) := rfl

/-- The pullback along the chosen retraction `r_U : 𝔽^d ⟶ U` lands in the fixed set of
`boundedRankIdempotent 𝔽 U`. -/
lemma mem_boundedRankFixedSpace_unit {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) (y : S.obj (op U)) :
    S.map (ObjectProperty.homMk (fgModuleFinRetract 𝔽 U.property).r :
        fgModuleFinRankObj 𝔽 d ⟶ U).op y ∈
      {z : ((boundedRankEvalAction 𝔽 d).obj S).V |
        (((boundedRankEvalAction 𝔽 d).obj S).ρ
          (MulOpposite.op (boundedRankIdempotent 𝔽 U))).asHom z = z} := by
  let ret := fgModuleFinRetract 𝔽 U.property
  let rHom : fgModuleFinRankObj 𝔽 d ⟶ U := ObjectProperty.homMk ret.r
  let eHom : fgModuleFinRankObj 𝔽 d ⟶ fgModuleFinRankObj 𝔽 d :=
    ObjectProperty.homMk (boundedRankIdempotent 𝔽 U).asHom
  change S.map eHom.op (S.map rHom.op y) = S.map rHom.op y
  have he : eHom ≫ rHom = rHom := by
    apply ObjectProperty.hom_ext
    change (ret.r ≫ ret.i) ≫ ret.r = ret.r
    rw [Category.assoc, ret.retract, Category.comp_id]
  have hmap := ConcreteCategory.congr_hom (S.map_comp rHom.op eHom.op).symm y
  rw [← op_comp, he] at hmap
  exact hmap

/-- Continuous map $S(U) \to \{z \in S(\mathbb{F}^d) \mid z \cdot e_U = z\}$ sending $y \in S(U)$
to $S(r_U^{\mathrm{op}})(y)$ along the chosen retraction $r_U : \mathbb{F}^d \to U$. -/
noncomputable def boundedRankUnitComponentHom {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    S.obj (op U) ⟶ boundedRankFixedSpace 𝔽 ((boundedRankEvalAction 𝔽 d).obj S) U :=
  CompHausLike.ofHom _
    { toFun := fun y ↦
        ⟨S.map (ObjectProperty.homMk (fgModuleFinRetract 𝔽 U.property).r :
            fgModuleFinRankObj 𝔽 d ⟶ U).op y,
          mem_boundedRankFixedSpace_unit 𝔽 S U y⟩
      continuous_toFun := Continuous.subtype_mk (S.map _).hom.hom.continuous _ }

/-- Definitional unfolding of `boundedRankUnitComponentHom`. -/
lemma boundedRankUnitComponentHom_def {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    boundedRankUnitComponentHom 𝔽 S U =
      CompHausLike.ofHom _
        { toFun := fun y ↦
            ⟨S.map (ObjectProperty.homMk (fgModuleFinRetract 𝔽 U.property).r :
                fgModuleFinRankObj 𝔽 d ⟶ U).op y,
              mem_boundedRankFixedSpace_unit 𝔽 S U y⟩
          continuous_toFun := Continuous.subtype_mk (S.map _).hom.hom.continuous _ } := rfl

/-- Underlying value in `S.obj (op (fgModuleFinRankObj 𝔽 d))` of
`boundedRankUnitComponentHom 𝔽 S U y`. -/
@[simp, grind =]
lemma boundedRankUnitComponentHom_coe {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) (y : S.obj (op U)) :
    ((boundedRankUnitComponentHom 𝔽 S U y).1 : S.obj (op (fgModuleFinRankObj 𝔽 d))) =
      S.map (ObjectProperty.homMk (fgModuleFinRetract 𝔽 U.property).r :
        fgModuleFinRankObj 𝔽 d ⟶ U).op y := rfl

/-- Continuous map $\{z \in S(\mathbb{F}^d) \mid z \cdot e_U = z\} \to S(U)$ sending an
idempotent-fixed element $x$ to $S(i_U^{\mathrm{op}})(x)$ along the chosen section
$i_U : U \to \mathbb{F}^d$. -/
noncomputable def boundedRankUnitComponentInv {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    boundedRankFixedSpace 𝔽 ((boundedRankEvalAction 𝔽 d).obj S) U ⟶ S.obj (op U) :=
  CompHausLike.ofHom _
    { toFun := fun x ↦
        S.map (ObjectProperty.homMk (fgModuleFinRetract 𝔽 U.property).i :
          U ⟶ fgModuleFinRankObj 𝔽 d).op x.1
      continuous_toFun := (S.map _).hom.hom.continuous.comp continuous_subtype_val }

/-- Definitional unfolding of `boundedRankUnitComponentInv`. -/
lemma boundedRankUnitComponentInv_def {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory) :
    boundedRankUnitComponentInv 𝔽 S U =
      CompHausLike.ofHom _
        { toFun := fun (x : boundedRankFixedSpace 𝔽 ((boundedRankEvalAction 𝔽 d).obj S) U) ↦
            S.map (ObjectProperty.homMk (fgModuleFinRetract 𝔽 U.property).i :
              U ⟶ fgModuleFinRankObj 𝔽 d).op x.1
          continuous_toFun := (S.map _).hom.hom.continuous.comp continuous_subtype_val } := rfl

/-- Pointwise evaluation of `boundedRankUnitComponentInv 𝔽 S U`. -/
@[simp, grind =]
lemma boundedRankUnitComponentInv_apply {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (U : (fgModuleRankLE 𝔽 d).FullSubcategory)
    (x : boundedRankFixedSpace 𝔽 ((boundedRankEvalAction 𝔽 d).obj S) U) :
    boundedRankUnitComponentInv 𝔽 S U x =
      S.map (ObjectProperty.homMk (fgModuleFinRetract 𝔽 U.property).i :
        U ⟶ fgModuleFinRankObj 𝔽 d).op x.1 := rfl

/-- Isomorphism in `Profinite` identifying $S(U)$ with the idempotent fixed-point subspace
$\{z \in S(\mathbb{F}^d) \mid z \cdot e_U = z\}$ for an object $U$ of
`(fgModuleRankLE 𝔽 d).FullSubcategory`. -/
noncomputable def boundedRankUnitComponent {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (U : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    S.obj U ≅ ((boundedRankEvalAction 𝔽 d ⋙ boundedRankFromAction 𝔽 d).obj S).obj U where
  hom := boundedRankUnitComponentHom 𝔽 S (unop U)
  inv := boundedRankUnitComponentInv 𝔽 S (unop U)
  hom_inv_id := by
    ext y
    let ret := fgModuleFinRetract 𝔽 (unop U).property
    let rHom : fgModuleFinRankObj 𝔽 d ⟶ unop U := ObjectProperty.homMk ret.r
    let iHom : unop U ⟶ fgModuleFinRankObj 𝔽 d := ObjectProperty.homMk ret.i
    have hri : iHom ≫ rHom = 𝟙 (unop U) := by apply ObjectProperty.hom_ext; exact ret.retract
    have hmap := ConcreteCategory.congr_hom (S.map_comp rHom.op iHom.op).symm y
    rw [← op_comp, hri, op_id, S.map_id] at hmap
    exact hmap
  inv_hom_id := by
    ext x; apply Subtype.ext
    let ret := fgModuleFinRetract 𝔽 (unop U).property
    let rHom : fgModuleFinRankObj 𝔽 d ⟶ unop U := ObjectProperty.homMk ret.r
    let iHom : unop U ⟶ fgModuleFinRankObj 𝔽 d := ObjectProperty.homMk ret.i
    let eHom : fgModuleFinRankObj 𝔽 d ⟶ fgModuleFinRankObj 𝔽 d :=
      ObjectProperty.homMk (boundedRankIdempotent 𝔽 (unop U)).asHom
    have her : rHom ≫ iHom = eHom := rfl
    have hmap := ConcreteCategory.congr_hom (S.map_comp iHom.op rHom.op).symm x.1
    rw [← op_comp, her] at hmap
    exact hmap.trans x.2

/-- Definitional unfolding of `boundedRankUnitComponent`. -/
lemma boundedRankUnitComponent_def {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (U : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    boundedRankUnitComponent 𝔽 S U =
      { hom := boundedRankUnitComponentHom 𝔽 S (unop U)
        inv := boundedRankUnitComponentInv 𝔽 S (unop U)
        hom_inv_id := (boundedRankUnitComponent 𝔽 S U).hom_inv_id
        inv_hom_id := (boundedRankUnitComponent 𝔽 S U).inv_hom_id } := rfl

/-- The forward morphism of `boundedRankUnitComponent 𝔽 S U` is `boundedRankUnitComponentHom`. -/
@[simp, grind =]
lemma boundedRankUnitComponent_hom {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (U : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    (boundedRankUnitComponent 𝔽 S U).hom = boundedRankUnitComponentHom 𝔽 S (unop U) := rfl

/-- The inverse morphism of `boundedRankUnitComponent 𝔽 S U` is `boundedRankUnitComponentInv`. -/
@[simp, grind =]
lemma boundedRankUnitComponent_inv {d : ℕ}
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (U : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    (boundedRankUnitComponent 𝔽 S U).inv = boundedRankUnitComponentInv 𝔽 S (unop U) := rfl

/-- Unit natural isomorphism $\mathrm{Id} \xrightarrow{\sim}
\mathrm{boundedRankEvalAction} \ggg \mathrm{boundedRankFromAction}$. -/
noncomputable def boundedRankActionUnitIso (d : ℕ) :
    𝟭 (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) ≅
      boundedRankEvalAction 𝔽 d ⋙ boundedRankFromAction 𝔽 d :=
  NatIso.ofComponents
    (fun S ↦ NatIso.ofComponents (boundedRankUnitComponent 𝔽 S) fun {U₁ U₂} f ↦ by
      ext y; apply Subtype.ext
      let ret₁ := fgModuleFinRetract 𝔽 (unop U₁).property
      let ret₂ := fgModuleFinRetract 𝔽 (unop U₂).property
      let r₁ : fgModuleFinRankObj 𝔽 d ⟶ unop U₁ := ObjectProperty.homMk ret₁.r
      let r₂ : fgModuleFinRankObj 𝔽 d ⟶ unop U₂ := ObjectProperty.homMk ret₂.r
      let fTilde : fgModuleFinRankObj 𝔽 d ⟶ fgModuleFinRankObj 𝔽 d :=
        ObjectProperty.homMk (ret₂.r ≫ f.unop.hom ≫ ret₁.i)
      have hcomm : fTilde ≫ r₁ = r₂ ≫ f.unop := by
        apply ObjectProperty.hom_ext
        change (ret₂.r ≫ f.unop.hom ≫ ret₁.i) ≫ ret₁.r = ret₂.r ≫ f.unop.hom
        rw [Category.assoc, Category.assoc, ret₁.retract, Category.comp_id]
      have hlhs := ConcreteCategory.congr_hom (S.map_comp f r₂.op).symm y
      have hrhs := ConcreteCategory.congr_hom (S.map_comp r₁.op fTilde.op).symm y
      have hf : f = f.unop.op := rfl
      rw [hf, ← op_comp, ← hcomm, op_comp] at hlhs
      exact hlhs.trans hrhs.symm)
    fun {S₁ S₂} η ↦ by
      ext ⟨U⟩ y; apply Subtype.ext
      let ret := fgModuleFinRetract 𝔽 U.property
      let rHom : fgModuleFinRankObj 𝔽 d ⟶ U := ObjectProperty.homMk ret.r
      exact (ConcreteCategory.congr_hom (η.naturality rHom.op) y).symm

/-- Definitional unfolding of `boundedRankActionUnitIso`. -/
lemma boundedRankActionUnitIso_def (d : ℕ) :
    (boundedRankActionUnitIso 𝔽 d :
      𝟭 (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) ≅ _) =
      NatIso.ofComponents
        (fun S ↦ NatIso.ofComponents (boundedRankUnitComponent 𝔽 S)
          fun {_ _} f ↦ ((boundedRankActionUnitIso 𝔽 d).hom.app S).naturality f)
        fun {_ _} η ↦ (boundedRankActionUnitIso 𝔽 d).hom.naturality η := rfl

/-- Component at `S` and `U` of `(boundedRankActionUnitIso 𝔽 d).hom`. -/
@[simp, grind =]
lemma boundedRankActionUnitIso_hom_app_app (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (U : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    ((boundedRankActionUnitIso 𝔽 d).hom.app S).app U =
      boundedRankUnitComponentHom 𝔽 S (unop U) := rfl

/-- Component at `S` and `U` of `(boundedRankActionUnitIso 𝔽 d).inv`. -/
@[simp, grind =]
lemma boundedRankActionUnitIso_inv_app_app (d : ℕ)
    (S : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w})
    (U : ((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ) :
    ((boundedRankActionUnitIso 𝔽 d).inv.app S).app U =
      boundedRankUnitComponentInv 𝔽 S (unop U) := rfl

/-- Acting by the retraction at `fgModuleFinRankObj 𝔽 d` lands in the fixed set of its
idempotent. -/
lemma mem_boundedRankFixedSpace_counit (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) (z : A.V) :
    (A.ρ (MulOpposite.op (End.of
        (fgModuleFinRetract 𝔽 (fgModuleRankLE_fgModuleFin 𝔽 d)).r))).asHom z ∈
      {w : A.V | (A.ρ (MulOpposite.op
        (boundedRankIdempotent 𝔽 (fgModuleFinRankObj 𝔽 d)))).asHom w = w} := by
  rw [boundedRankIdempotent_fgModuleFinRankObj]
  have h1 : (A.ρ 1).asHom = 𝟙 A.V := congrArg End.asHom A.ρ.map_one
  change (A.ρ 1).asHom _ = _; rw [h1]; rfl

/-- Isomorphism in `Profinite` between the $\mathbb{F}^d$-component fixed-point space
$\{x \in A.V \mid x \cdot e_{\mathbb{F}^d} = x\}$ and `A.V` for a profinite right
$\mathrm{End}(\mathbb{F}^d)$-set `A`. -/
noncomputable def boundedRankCounitBaseIso (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :
    boundedRankFixedSpace 𝔽 A (fgModuleFinRankObj 𝔽 d) ≅ A.V :=
  let ret₀ := fgModuleFinRetract 𝔽 (fgModuleRankLE_fgModuleFin 𝔽 d)
  have hri₀ : ret₀.r ≫ ret₀.i = 𝟙 (fgModuleFin 𝔽 d) :=
    fgModuleFinRetract_r_comp_i_of_finrank_eq 𝔽 _ (finrank_fgModuleFin 𝔽 d)
  { hom := CompHausLike.ofHom _
      { toFun := fun (x : boundedRankFixedSpace 𝔽 A (fgModuleFinRankObj 𝔽 d)) ↦
          (A.ρ (MulOpposite.op (End.of ret₀.i))).asHom x.1
        continuous_toFun := (A.ρ _).asHom.hom.hom.continuous.comp continuous_subtype_val }
    inv := CompHausLike.ofHom _
      { toFun := fun z ↦
          (⟨(A.ρ (MulOpposite.op (End.of ret₀.r))).asHom z,
              mem_boundedRankFixedSpace_counit 𝔽 d A z⟩ :
            boundedRankFixedSpace 𝔽 A (fgModuleFinRankObj 𝔽 d))
        continuous_toFun := Continuous.subtype_mk (A.ρ _).asHom.hom.hom.continuous _ }
    hom_inv_id := by
      ext x; apply Subtype.ext
      have hm := action_op_comp 𝔽 A ret₀.r ret₀.i
      rw [hri₀] at hm
      have h1 : (A.ρ (MulOpposite.op (End.of (𝟙 (fgModuleFin 𝔽 d))))).asHom = 𝟙 A.V :=
        congrArg End.asHom A.ρ.map_one
      rw [h1] at hm
      exact (ConcreteCategory.congr_hom hm x.1).symm
    inv_hom_id := by
      ext z; have hm := action_op_comp 𝔽 A ret₀.i ret₀.r
      rw [ret₀.retract] at hm
      have h1 : (A.ρ (MulOpposite.op (End.of (𝟙 (fgModuleFin 𝔽 d))))).asHom = 𝟙 A.V :=
        congrArg End.asHom A.ρ.map_one
      rw [h1] at hm
      exact (ConcreteCategory.congr_hom hm z).symm }

/-- Definitional unfolding of `boundedRankCounitBaseIso`. -/
lemma boundedRankCounitBaseIso_def (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :
    boundedRankCounitBaseIso 𝔽 d A =
      { hom := CompHausLike.ofHom _
          { toFun := fun (x : boundedRankFixedSpace 𝔽 A (fgModuleFinRankObj 𝔽 d)) ↦
              (A.ρ (MulOpposite.op (End.of
                (fgModuleFinRetract 𝔽 (fgModuleRankLE_fgModuleFin 𝔽 d)).i))).asHom x.1
            continuous_toFun := (A.ρ _).asHom.hom.hom.continuous.comp continuous_subtype_val }
        inv := (boundedRankCounitBaseIso 𝔽 d A).inv
        hom_inv_id := (boundedRankCounitBaseIso 𝔽 d A).hom_inv_id
        inv_hom_id := (boundedRankCounitBaseIso 𝔽 d A).inv_hom_id } := rfl

/-- Pointwise evaluation of `(boundedRankCounitBaseIso 𝔽 d A).hom`. -/
@[simp, grind =]
lemma boundedRankCounitBaseIso_hom_apply (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ)
    (x : boundedRankFixedSpace 𝔽 A (fgModuleFinRankObj 𝔽 d)) :
    (boundedRankCounitBaseIso 𝔽 d A).hom x =
      (A.ρ (MulOpposite.op (End.of
        (fgModuleFinRetract 𝔽 (fgModuleRankLE_fgModuleFin 𝔽 d)).i))).asHom x.1 := rfl

/-- Underlying value in `A.V` of `(boundedRankCounitBaseIso 𝔽 d A).inv z`. -/
@[simp, grind =]
lemma boundedRankCounitBaseIso_inv_coe (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) (z : A.V) :
    (((boundedRankCounitBaseIso 𝔽 d A).inv z).1 : A.V) =
      (A.ρ (MulOpposite.op (End.of
        (fgModuleFinRetract 𝔽 (fgModuleRankLE_fgModuleFin 𝔽 d)).r))).asHom z := rfl

/-- Equivariant isomorphism in `Action Profinite (End (fgModuleFin 𝔽 d))ᵐᵒᵖ` identifying the
evaluation at $\mathbb{F}^d$ of the reconstructed bounded-rank presheaf of `A` with `A`. -/
noncomputable def boundedRankCounitComponent (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :
    (boundedRankFromAction 𝔽 d ⋙ boundedRankEvalAction 𝔽 d).obj A ≅ A :=
  let ret₀ := fgModuleFinRetract 𝔽 (fgModuleRankLE_fgModuleFin 𝔽 d)
  Action.mkIso (boundedRankCounitBaseIso 𝔽 d A) fun g ↦ by
    ext x
    let α : fgModuleFin 𝔽 d ⟶ fgModuleFin 𝔽 d := g.unop.asHom
    have hg : g = MulOpposite.op (End.of α) := rfl
    rw [hg]
    have h1 := action_op_comp 𝔽 A ret₀.i (ret₀.r ≫ α ≫ ret₀.i)
    have h2 := action_op_comp 𝔽 A α ret₀.i
    have heq : ret₀.i ≫ (ret₀.r ≫ α ≫ ret₀.i) = α ≫ ret₀.i := by
      rw [← Category.assoc, ret₀.retract, Category.id_comp]
    rw [heq] at h1
    exact ConcreteCategory.congr_hom (h1.symm.trans h2) x.1

/-- Definitional unfolding of `boundedRankCounitComponent`. -/
lemma boundedRankCounitComponent_def (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :
    boundedRankCounitComponent 𝔽 d A =
      Action.mkIso (boundedRankCounitBaseIso 𝔽 d A)
        fun g ↦ (boundedRankCounitComponent 𝔽 d A).hom.comm g := rfl

/-- Underlying morphism of `(boundedRankCounitComponent 𝔽 d A).hom` is
`(boundedRankCounitBaseIso 𝔽 d A).hom`. -/
@[simp, grind =]
lemma boundedRankCounitComponent_hom_hom (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :
    (boundedRankCounitComponent 𝔽 d A).hom.hom = (boundedRankCounitBaseIso 𝔽 d A).hom := rfl

/-- Underlying morphism of `(boundedRankCounitComponent 𝔽 d A).inv` is
`(boundedRankCounitBaseIso 𝔽 d A).inv`. -/
@[simp, grind =]
lemma boundedRankCounitComponent_inv_hom (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :
    (boundedRankCounitComponent 𝔽 d A).inv.hom = (boundedRankCounitBaseIso 𝔽 d A).inv := rfl

/-- Counit natural isomorphism $\mathrm{boundedRankFromAction} \ggg \mathrm{boundedRankEvalAction}
\xrightarrow{\sim} \mathrm{Id}$. -/
noncomputable def boundedRankActionCounitIso (d : ℕ) :
    boundedRankFromAction 𝔽 d ⋙ boundedRankEvalAction 𝔽 d ≅
      𝟭 (Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :=
  let ret₀ := fgModuleFinRetract 𝔽 (fgModuleRankLE_fgModuleFin 𝔽 d)
  NatIso.ofComponents (boundedRankCounitComponent 𝔽 d) fun {_ _} ψ ↦
    Action.Hom.ext <| by
      ext x; exact (ConcreteCategory.congr_hom (ψ.comm (MulOpposite.op (End.of ret₀.i))) x.1).symm

/-- Definitional unfolding of `boundedRankActionCounitIso`. -/
lemma boundedRankActionCounitIso_def (d : ℕ) :
    (boundedRankActionCounitIso 𝔽 d :
      boundedRankFromAction 𝔽 d ⋙ boundedRankEvalAction 𝔽 d ≅ _) =
      NatIso.ofComponents (boundedRankCounitComponent 𝔽 d)
        fun {_ _} ψ ↦ (boundedRankActionCounitIso 𝔽 d).hom.naturality ψ := rfl

/-- Component at `A` of `(boundedRankActionCounitIso 𝔽 d).hom`. -/
@[simp, grind =]
lemma boundedRankActionCounitIso_hom_app (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :
    (boundedRankActionCounitIso 𝔽 d).hom.app A = (boundedRankCounitComponent 𝔽 d A).hom := rfl

/-- Component at `A` of `(boundedRankActionCounitIso 𝔽 d).inv`. -/
@[simp, grind =]
lemma boundedRankActionCounitIso_inv_app (d : ℕ)
    (A : Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ) :
    (boundedRankActionCounitIso 𝔽 d).inv.app A = (boundedRankCounitComponent 𝔽 d A).inv := rfl

/-- Categorical equivalence identifying profinite presheaves on
`(fgModuleRankLE 𝔽 d).FullSubcategory` with profinite spaces equipped with a continuous right
$\mathrm{End}(\mathbb{F}^d)$-action. -/
noncomputable def boundedRankProfiniteActionEquivalence (d : ℕ) :
    (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) ≌
      Action Profinite.{w} (End (fgModuleFin 𝔽 d))ᵐᵒᵖ where
  functor := boundedRankEvalAction 𝔽 d
  inverse := boundedRankFromAction 𝔽 d
  unitIso := boundedRankActionUnitIso 𝔽 d
  counitIso := boundedRankActionCounitIso 𝔽 d
  functor_unitIso_comp S := Action.Hom.ext <| by
    ext x
    let ret₀ := fgModuleFinRetract 𝔽 (fgModuleRankLE_fgModuleFin 𝔽 d)
    let rHom : fgModuleFinRankObj 𝔽 d ⟶ fgModuleFinRankObj 𝔽 d := ObjectProperty.homMk ret₀.r
    let iHom : fgModuleFinRankObj 𝔽 d ⟶ fgModuleFinRankObj 𝔽 d := ObjectProperty.homMk ret₀.i
    have hri : iHom ≫ rHom = 𝟙 (fgModuleFinRankObj 𝔽 d) := ObjectProperty.hom_ext _ ret₀.retract
    have hmap := ConcreteCategory.congr_hom (S.map_comp rHom.op iHom.op).symm x
    rw [← op_comp, hri, op_id, S.map_id] at hmap
    exact hmap

/-- Definitional unfolding of `boundedRankProfiniteActionEquivalence`. -/
lemma boundedRankProfiniteActionEquivalence_def (d : ℕ) :
    (boundedRankProfiniteActionEquivalence 𝔽 d :
      (((fgModuleRankLE 𝔽 d).FullSubcategory)ᵒᵖ ⥤ Profinite.{w}) ≌ _) =
      { functor := boundedRankEvalAction 𝔽 d
        inverse := boundedRankFromAction 𝔽 d
        unitIso := boundedRankActionUnitIso 𝔽 d
        counitIso := boundedRankActionCounitIso 𝔽 d
        functor_unitIso_comp :=
          (boundedRankProfiniteActionEquivalence 𝔽 d).functor_unitIso_comp } := rfl

/-- The forward functor of `boundedRankProfiniteActionEquivalence` is `boundedRankEvalAction`. -/
@[simp, grind =]
lemma boundedRankProfiniteActionEquivalence_functor (d : ℕ) :
    (boundedRankProfiniteActionEquivalence.{w, u} 𝔽 d).functor = boundedRankEvalAction 𝔽 d := rfl

/-- The inverse functor of `boundedRankProfiniteActionEquivalence` is `boundedRankFromAction`. -/
@[simp, grind =]
lemma boundedRankProfiniteActionEquivalence_inverse (d : ℕ) :
    (boundedRankProfiniteActionEquivalence.{w, u} 𝔽 d).inverse = boundedRankFromAction 𝔽 d := rfl

/-- The unit isomorphism of `boundedRankProfiniteActionEquivalence` is
`boundedRankActionUnitIso`. -/
@[simp, grind =]
lemma boundedRankProfiniteActionEquivalence_unitIso (d : ℕ) :
    (boundedRankProfiniteActionEquivalence.{w, u} 𝔽 d).unitIso = boundedRankActionUnitIso 𝔽 d :=
  rfl

/-- The counit isomorphism of `boundedRankProfiniteActionEquivalence` is
`boundedRankActionCounitIso`. -/
@[simp, grind =]
lemma boundedRankProfiniteActionEquivalence_counitIso (d : ℕ) :
    (boundedRankProfiniteActionEquivalence.{w, u} 𝔽 d).counitIso =
      boundedRankActionCounitIso 𝔽 d := rfl

end BoundedRankActionEquivalence

end CategoryTheory
