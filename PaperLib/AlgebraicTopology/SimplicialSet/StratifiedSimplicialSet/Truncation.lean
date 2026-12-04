module

public import PaperLib.AlgebraicTopology.SimplicialSet.StratifiedSimplicialSet.Defs
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.Basic

/-!
# Truncation, Trivialization, Core, and Marked Simplicial Set Bridge

This module develops the maximal thin core `thinCore` (`sharp ⊣ thinCore`), the `k`-truncation,
`k`-trivialization, and `k`-core functors (`truncFunctor k ⊣ coskFunctor k ⊣ coreFunctor k`) with
their idempotent comonad/monad structures and `k = 0` specializations, simplex marking extensions
and right-lifting criteria for `IsKTrivial k X`, and the reflection `toMarkedSSet ⊣ fromMarkedSSet`
identifying `TauCeti.MarkedSSet` with `1`-trivial stratified simplicial sets.

Note that the `cosk*` declarations (`coskStrat`, `coskFunctor`, `coskMonad`, etc.) denote the
`k`-trivialization $\mathrm{tr}_k$ on stratifications (marking all simplices in dimensions `> k`),
rather than the simplicial coskeleton functor on underlying simplicial sets.

## Main declarations

- `PaperLib.StratSSet.thinSubcomplex`, `PaperLib.StratSSet.thinCore`,
  `PaperLib.StratSSet.sharpThinCoreAdj`: maximal thin subcomplex and right adjoint `U_♯` to `sharp`.
- `PaperLib.StratSSet.truncFunctor`, `PaperLib.StratSSet.coskFunctor`,
  `PaperLib.StratSSet.truncCoskAdj`, `PaperLib.StratSSet.coreSubcomplex`,
  `PaperLib.StratSSet.coreFunctor`, `PaperLib.StratSSet.coskCoreAdj`: `k`-truncation,
  `k`-trivialization, and `k`-core functors and their adjunctions.
- `PaperLib.StratSSet.truncComonad`, `PaperLib.StratSSet.coskMonad`,
  `PaperLib.StratSSet.coreComonad`, `PaperLib.StratSSet.coskTowerNatTrans`,
  `PaperLib.StratSSet.coreTowerNatTrans`: idempotent comonad/monad structures and tower comparison
  transformations.
- `PaperLib.StratSSet.IsKTrivial`, `PaperLib.StratSSet.aboveDimMarkedSimplex`,
  `PaperLib.StratSSet.flatToAboveDimMarkedSimplex`, `PaperLib.StratSSet.oneTrivialEnvelope`:
  `k`-triviality, triviality extensions, `1`-trivial envelopes, and lifting criteria.
- `PaperLib.StratSSet.toMarkedSSet`, `PaperLib.StratSSet.fromMarkedSSet`,
  `PaperLib.StratSSet.toFromMarkedAdj`, `PaperLib.StratSSet.fullyFaithfulFromMarkedSSet`:
  adjunction and `1`-trivial equivalence with `TauCeti.MarkedSSet`.

## References

* [D. R. B. Verity, *Weak complicial sets I. Basic homotopy theory*][verity_2008_weak] (2008),
  Adv. Math. 219(4), 1081--1149, doi:10.1016/j.aim.2008.06.003.
* [E. Riehl and D. Verity, *Elements of ∞-Category Theory*][RiehlVerity2022] (2022), Cambridge
  Studies in Advanced Mathematics, Cambridge University Press, doi:10.1017/9781108936880.
-/

public section

universe u

open CategoryTheory Opposite
open scoped Simplicial

namespace PaperLib.StratSSet

/-- `X` is *`k`-trivial* (`k : ℕ`) if every simplex of dimension `> k` is marked in `X`. -/
@[expose]
def IsKTrivial (k : ℕ) (X : StratSSet.{u}) : Prop :=
  ∀ ⦃m : ℕ⦄, k < m → ∀ x : X.obj _⦋m⦌, X.IsMarked x

/-- `X` is `k`-trivial iff every simplex of dimension `m > k` is marked in `X`. -/
lemma isKTrivial_iff (k : ℕ) (X : StratSSet.{u}) :
    IsKTrivial k X ↔ ∀ ⦃m : ℕ⦄, k < m → ∀ x : X.obj _⦋m⦌, X.IsMarked x := Iff.rfl

/-- Every maximally stratified simplicial set `X^♯` is `k`-trivial for all `k : ℕ`. -/
lemma isKTrivial_sharp (k : ℕ) (X : SSet.{u}) : IsKTrivial k (sharp.obj X) :=
  fun _ hm x ↦ (isMarked_sharp_iff X x).mpr (by lia)

/-- The minimally stratified `1`-simplex `Δ[1]^♭` is not `0`-trivial. -/
lemma not_isKTrivial_zero_flat_stdSimplex_one : ¬ IsKTrivial 0 (flat.{u}.obj Δ[1]) :=
  fun h ↦ stdSimplex_one_id_notMem_degenerate (h Nat.one_pos _)

/-- Monotonicity of `k`-triviality: if `k ≤ l` and `X` is `k`-trivial, then `X` is `l`-trivial. -/
lemma IsKTrivial.mono {k l : ℕ} {X : StratSSet.{u}} (hkl : k ≤ l) (h : IsKTrivial k X) :
    IsKTrivial l X := fun _ hm x ↦ h (lt_of_le_of_lt hkl hm) x

/-- `k`-triviality is preserved along isomorphisms in `StratSSet`. -/
lemma IsKTrivial.of_iso {k : ℕ} {X Y : StratSSet.{u}} (e : X ≅ Y) (hX : IsKTrivial k X) :
    IsKTrivial k Y := by
  intro m hm y
  have hy := e.hom.map_marked (hX hm (e.inv.map.app (op ⦋m⦌) y))
  have hinv : e.hom.map.app (op ⦋m⦌) (e.inv.map.app (op ⦋m⦌) y) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.map e.inv_hom_id) (op ⦋m⦌)) y
  rwa [hinv] at hy

/-- Isomorphic stratified simplicial sets have equivalent `k`-triviality. -/
lemma isKTrivial_congr {k : ℕ} {X Y : StratSSet.{u}} (e : X ≅ Y) :
    IsKTrivial k X ↔ IsKTrivial k Y := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

private lemma map_op_app_isMarked {X Y : StratSSet.{u}} (f : X ⟶ Y) {d : SimplexCategoryᵒᵖ}
    {x : X.obj.obj d} {m : ℕ} (α : ⦋m⦌ ⟶ d.unop) (hx : X.IsMarked (X.obj.map α.op x)) :
    Y.IsMarked (Y.obj.map α.op (f.map.app d x)) := by
  have hnat := ConcreteCategory.congr_hom (f.map.naturality α.op) x
  simp only [ConcreteCategory.comp_apply] at hnat
  rw [← hnat]; exact f.map_marked hx

/-- Largest subcomplex of `X.obj` whose positive-dimensional simplices are all marked in `X`. -/
@[expose, simps] def thinSubcomplex (X : StratSSet.{u}) : X.obj.Subcomplex where
  obj d := {x : X.obj.obj d | ∀ (m : ℕ), 1 ≤ m → ∀ (α : ⦋m⦌ ⟶ d.unop),
    X.IsMarked (X.obj.map α.op x)}
  map φ _ hx m hm α := by
    have hcomp := hx m hm (α ≫ φ.unop); rw [op_comp, Functor.map_comp_apply] at hcomp; exact hcomp

/-- Every positive-dimensional simplex belonging to `thinSubcomplex X` is marked in `X`. -/
lemma isMarked_of_mem_thinSubcomplex {X : StratSSet.{u}} {m : ℕ} (hm : 1 ≤ m) {x : X.obj _⦋m⦌}
    (hx : x ∈ (thinSubcomplex X).obj (op ⦋m⦌)) : X.IsMarked x := by
  simpa using hx m hm (𝟙 ⦋m⦌)

/-- `thinSubcomplex X` is the largest simplicial subset of `X.obj` whose positive-dimensional
simplices are all marked in `X`. -/
lemma le_thinSubcomplex_iff {X : StratSSet.{u}} (A : X.obj.Subcomplex) :
    A ≤ thinSubcomplex X ↔
      ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ ⦃x : X.obj _⦋m⦌⦄, x ∈ A.obj (op ⦋m⦌) → X.IsMarked x :=
  ⟨fun h _ hm _ hx ↦ isMarked_of_mem_thinSubcomplex hm (h _ hx),
   fun h _ _ hx _ hm α ↦ h hm (A.map α.op hx)⟩

/-- Right adjoint `thinCore : StratSSet ⥤ SSet` (`U_♯`) to `sharp` via `thinSubcomplex`. -/
@[expose, simps! obj] def thinCore : StratSSet.{u} ⥤ SSet.{u} where
  obj X := (thinSubcomplex X).toSSet
  map {X _} f := SSet.Subcomplex.lift ((thinSubcomplex X).ι ≫ f.map) (by
    rintro d _ ⟨x, rfl⟩ m hm α; exact map_op_app_isMarked f α (x.2 m hm α))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Definitional unfolding of `thinCore.obj X`. -/
lemma thinCore_def (X : StratSSet.{u}) : thinCore.obj X = (thinSubcomplex X).toSSet := rfl

/-- Naturality of `(thinSubcomplex _).ι` with respect to `thinCore.map f`. -/
@[simp, grind =, reassoc] lemma thinCore_map_ι {X Y : StratSSet.{u}} (f : X ⟶ Y) :
    thinCore.map f ≫ (thinSubcomplex Y).ι = (thinSubcomplex X).ι ≫ f.map := rfl

/-- Evaluation of `thinCore.map f` agrees on underlying simplices with `f.map`. -/
@[simp, grind =] lemma thinCore_map_app_val {X Y : StratSSet.{u}} (f : X ⟶ Y)
    (d : SimplexCategoryᵒᵖ) (x : (thinCore.obj X).obj d) :
    ((thinCore.map f).app d x).val = f.map.app d x.val := rfl

/-- Equivalence `(sharp.obj K ⟶ X) ≃ (K ⟶ thinCore.obj X)` witnessing `sharp ⊣ thinCore`. -/
@[expose]
def sharpThinCoreHomEquiv (K : SSet.{u}) (X : StratSSet.{u}) :
    (sharp.obj K ⟶ X) ≃ (K ⟶ thinCore.obj X) where
  toFun f := SSet.Subcomplex.lift f.map (by
    rintro d _ ⟨y, rfl⟩ m hm α
    exact map_op_app_isMarked (X := sharp.obj K) f α
      ((SSet.Stratification.mem_maximal_iff (K.map α.op y)).mpr hm))
  invFun g := Hom.mk (X := sharp.obj K) (Y := X) (g ≫ (thinSubcomplex X).ι) fun m y hy ↦ by
    let gy : (thinSubcomplex X).toSSet _⦋m⦌ := g.app (op ⦋m⦌) y
    have hprop := gy.2 m ((SSet.Stratification.mem_maximal_iff y).mp hy) (𝟙 ⦋m⦌)
    rw [op_id, CategoryTheory.Functor.map_id, types_id_apply] at hprop; exact hprop
  left_inv _ := hom_ext rfl
  right_inv _ := by ext; rfl

/-- Composing `sharpThinCoreHomEquiv K X f` with `(thinSubcomplex X).ι` recovers `f.map`. -/
@[simp, grind =, reassoc] lemma sharpThinCoreHomEquiv_apply_ι {K : SSet.{u}} {X : StratSSet.{u}}
    (f : sharp.obj K ⟶ X) : sharpThinCoreHomEquiv K X f ≫ (thinSubcomplex X).ι = f.map := rfl

/-- Evaluation of `sharpThinCoreHomEquiv K X f` agrees on underlying simplices with `f.map`. -/
@[simp, grind =] lemma sharpThinCoreHomEquiv_apply_app_val {K : SSet.{u}} {X : StratSSet.{u}}
    (f : sharp.obj K ⟶ X) (d : SimplexCategoryᵒᵖ) (y : K.obj d) :
    ((sharpThinCoreHomEquiv K X f).app d y).val = f.map.app d y := rfl

/-- The underlying simplicial map of `(sharpThinCoreHomEquiv K X).symm g` is
`g ≫ (thinSubcomplex X).ι`. -/
@[simp, grind =] lemma sharpThinCoreHomEquiv_symm_map {K : SSet.{u}} {X : StratSSet.{u}}
    (g : K ⟶ thinCore.obj X) :
    ((sharpThinCoreHomEquiv K X).symm g).map = g ≫ (thinSubcomplex X).ι := rfl

/-- The maximal stratification functor `sharp` is left adjoint to `thinCore` (`(-)^♯ ⊣ U_♯`). -/
@[expose]
def sharpThinCoreAdj : sharp.{u} ⊣ thinCore.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := sharpThinCoreHomEquiv
    homEquiv_naturality_left_symm := fun _ _ ↦ hom_ext (by ext; rfl)
    homEquiv_naturality_right := fun _ _ ↦ by ext; rfl }

/-- The hom-set equivalence of `sharpThinCoreAdj` at `(K, X)` is `sharpThinCoreHomEquiv K X`. -/
@[simp] lemma sharpThinCoreAdj_homEquiv (K : SSet.{u}) (X : StratSSet.{u}) :
    sharpThinCoreAdj.homEquiv K X = sharpThinCoreHomEquiv K X := rfl

/-- `k`-truncated stratification `truncStrat k S`, keeping `S` in degrees `≤ k` and degeneracies
above `k`. -/
@[expose]
def truncStrat (k : ℕ) {X : SSet.{u}} (S : SSet.Stratification X) : SSet.Stratification X :=
  SSet.Stratification.ofSets fun n ↦ if n ≤ k then S.val n else ∅

/-- Definitional unfolding of `truncStrat k S`. -/
lemma truncStrat_def (k : ℕ) {X : SSet.{u}} (S : SSet.Stratification X) :
    truncStrat k S = SSet.Stratification.ofSets fun n ↦ if n ≤ k then S.val n else ∅ := rfl

/-- An `n`-simplex belongs to `truncStrat k S` iff `1 ≤ n` and either it is degenerate or `n ≤ k`
and it belongs to `S`. -/
@[grind =] lemma mem_truncStrat_iff (k : ℕ) {X : SSet.{u}} (S : SSet.Stratification X) {n : ℕ}
    (x : X _⦋n⦌) : (truncStrat k S).Mem x ↔ 1 ≤ n ∧ (x ∈ X.degenerate n ∨ (n ≤ k ∧ S.Mem x)) := by
  rw [truncStrat_def, SSet.Stratification.mem_ofSets_iff]; split_ifs with h <;> simp [h]

/-- `k`-truncation of stratifications is idempotent. -/
@[simp, grind =] lemma truncStrat_idem (k : ℕ) {X : SSet.{u}} (S : SSet.Stratification X) :
    truncStrat k (truncStrat k S) = truncStrat k S := by
  ext n x; rw [mem_truncStrat_iff, mem_truncStrat_iff]; tauto

/-- The `k`-trivialized stratification `coskStrat k S`, keeping `S` in degrees `≤ k` and marking
all simplices in degrees `> k` (on stratifications, not simplicial coskeletons). -/
@[expose]
def coskStrat (k : ℕ) {X : SSet.{u}} (S : SSet.Stratification X) : SSet.Stratification X :=
  SSet.Stratification.ofSets fun n ↦ if n ≤ k then S.val n else Set.univ

/-- Definitional unfolding of `coskStrat k S`. -/
lemma coskStrat_def (k : ℕ) {X : SSet.{u}} (S : SSet.Stratification X) :
    coskStrat k S = SSet.Stratification.ofSets fun n ↦ if n ≤ k then S.val n else Set.univ := rfl

/-- An `n`-simplex belongs to `coskStrat k S` iff `1 ≤ n` and `n ≤ k` implies it belongs to `S`. -/
@[grind =] lemma mem_coskStrat_iff (k : ℕ) {X : SSet.{u}} (S : SSet.Stratification X) {n : ℕ}
    (x : X _⦋n⦌) : (coskStrat k S).Mem x ↔ 1 ≤ n ∧ (n ≤ k → S.Mem x) := by
  rw [coskStrat_def, SSet.Stratification.mem_ofSets_iff]
  split_ifs with h
  · exact ⟨fun ⟨hn, h2⟩ ↦ ⟨hn, fun _ ↦ h2.elim S.mem_of_mem_degenerate id⟩,
      fun ⟨hn, h2⟩ ↦ ⟨hn, Or.inr (h2 h)⟩⟩
  · simp [h]

/-- `k`-trivialization of stratifications is idempotent. -/
@[simp, grind =] lemma coskStrat_idem (k : ℕ) {X : SSet.{u}} (S : SSet.Stratification X) :
    coskStrat k (coskStrat k S) = coskStrat k S := by
  ext n x; rw [mem_coskStrat_iff, mem_coskStrat_iff]; tauto

/-- The `k`-truncation functor `truncFunctor k : StratSSet ⥤ StratSSet` ($\mathrm{sk}_k$). -/
@[expose, simps] def truncFunctor (k : ℕ) : StratSSet.{u} ⥤ StratSSet.{u} where
  obj X := ⟨X.obj, truncStrat k X.strat⟩
  map f := Hom.mk f.map fun _ _ hx ↦ by
    rw [isMarked_iff, mk_strat, mem_truncStrat_iff] at hx ⊢
    exact ⟨hx.1, hx.2.imp (fun hdeg ↦ SSet.degenerate_app_apply hdeg f.map)
      (fun ⟨hle, h⟩ ↦ ⟨hle, f.map_marked h⟩)⟩

/-- Definitional unfolding of `(truncFunctor k).obj X`. -/
lemma truncFunctor_def (k : ℕ) (X : StratSSet.{u}) :
    (truncFunctor k).obj X = ⟨X.obj, truncStrat k X.strat⟩ := rfl

/-- An `n`-simplex is marked in `(truncFunctor k).obj X` iff `1 ≤ n` and either it is degenerate or
`n ≤ k` and it is marked in `X`. -/
@[grind =] lemma isMarked_truncFunctor_obj_iff (k : ℕ) (X : StratSSet.{u}) {n : ℕ}
    (x : X.obj _⦋n⦌) : ((truncFunctor k).obj X).IsMarked x ↔
      1 ≤ n ∧ (x ∈ X.obj.degenerate n ∨ (n ≤ k ∧ X.IsMarked x)) := mem_truncStrat_iff k X.strat x

/-- At `k = 0`, `0`-truncation equips `X.obj` with its minimal (`flat`) stratification. -/
lemma truncFunctor_zero_obj (X : StratSSet.{u}) : (truncFunctor 0).obj X = flat.obj X.obj := by
  rw [truncFunctor_def, flat_obj_def]; congr 1; ext n x
  rw [mem_truncStrat_iff, SSet.Stratification.bot_eq_minimal, SSet.Stratification.mem_minimal_iff]
  cases n <;> simp

/-- Entire counit natural transformation `(truncFunctor k).obj X ⟶ X` ($\mathrm{sk}_k X \to X$). -/
@[expose]
def truncCounit (k : ℕ) : truncFunctor.{u} k ⟶ 𝟭 StratSSet.{u} where
  app X := Hom.mk (𝟙 X.obj) fun _ _ hx ↦
    ((isMarked_truncFunctor_obj_iff k X _).mp hx).2.elim X.isMarked_of_mem_degenerate And.right
  naturality _ _ _ := hom_ext (by ext; rfl)

/-- The underlying simplicial map of `(truncCounit k).app X` is `𝟙 X.obj`. -/
@[simp, grind =] lemma truncCounit_app_map (k : ℕ) (X : StratSSet.{u}) :
    ((truncCounit k).app X).map = 𝟙 X.obj := rfl

/-- For every `k : ℕ` and `X : StratSSet`, the counit `(truncCounit k).app X` is entire. -/
lemma isEntire_truncCounit_app (k : ℕ) (X : StratSSet.{u}) : IsEntire ((truncCounit k).app X) :=
  (isEntire_iff _).mpr (inferInstanceAs (IsIso (𝟙 X.obj)))

/-- Idempotence natural isomorphism `truncFunctor k ⋙ truncFunctor k ≅ truncFunctor k`. -/
@[expose]
def truncIdempotentIso (k : ℕ) : truncFunctor.{u} k ⋙ truncFunctor.{u} k ≅ truncFunctor.{u} k :=
  NatIso.ofComponents (fun X ↦ isoMk (Iso.refl X.obj) (by
    change truncStrat k (truncStrat k X.strat) = (truncStrat k X.strat).comap (𝟙 X.obj)
    rw [SSet.Stratification.comap_id, truncStrat_idem])) (fun _ ↦ hom_ext (by ext; rfl))

/-- The underlying simplicial map of `(truncIdempotentIso k).hom.app X` is `𝟙 X.obj`. -/
@[simp, grind =] lemma truncIdempotentIso_hom_app_map (k : ℕ) (X : StratSSet.{u}) :
    ((truncIdempotentIso k).hom.app X).map = 𝟙 X.obj := rfl

/-- The underlying simplicial map of `(truncIdempotentIso k).inv.app X` is `𝟙 X.obj`. -/
@[simp, grind =] lemma truncIdempotentIso_inv_app_map (k : ℕ) (X : StratSSet.{u}) :
    ((truncIdempotentIso k).inv.app X).map = 𝟙 X.obj := rfl

/-- Canonical idempotent comonad on `StratSSet` with underlying functor `truncFunctor k`. -/
@[expose, simps coe ε δ] def truncComonad (k : ℕ) : Comonad StratSSet.{u} where
  toFunctor := truncFunctor.{u} k
  ε := truncCounit.{u} k
  δ := (truncIdempotentIso.{u} k).inv
  coassoc _ := hom_ext (by ext; rfl)
  left_counit _ := hom_ext (by ext; rfl)
  right_counit _ := hom_ext (by ext; rfl)

/-- The comultiplication `(truncComonad k).δ` is an isomorphism, witnessing idempotence. -/
instance isIso_truncComonad_δ (k : ℕ) : IsIso (truncComonad.{u} k).δ :=
  inferInstanceAs (IsIso (truncIdempotentIso.{u} k).inv)

/-- The `k`-trivialization functor `coskFunctor k : StratSSet ⥤ StratSSet` ($\mathrm{tr}_k$),
keeping marked simplices in degrees `≤ k` and marking all simplices in degrees `> k`. -/
@[expose, simps] def coskFunctor (k : ℕ) : StratSSet.{u} ⥤ StratSSet.{u} where
  obj X := ⟨X.obj, coskStrat k X.strat⟩
  map f := Hom.mk f.map fun _ _ hx ↦ by
    rw [isMarked_iff, mk_strat, mem_coskStrat_iff] at hx ⊢
    exact ⟨hx.1, fun hle ↦ f.map_marked (hx.2 hle)⟩

/-- Definitional unfolding of `(coskFunctor k).obj X`. -/
lemma coskFunctor_def (k : ℕ) (X : StratSSet.{u}) :
    (coskFunctor k).obj X = ⟨X.obj, coskStrat k X.strat⟩ := rfl

/-- An `n`-simplex is marked in `(coskFunctor k).obj X` iff `1 ≤ n` and `n ≤ k` implies it is
marked in `X`. -/
@[grind =] lemma isMarked_coskFunctor_obj_iff (k : ℕ) (X : StratSSet.{u}) {n : ℕ}
    (x : X.obj _⦋n⦌) : ((coskFunctor k).obj X).IsMarked x ↔ 1 ≤ n ∧ (n ≤ k → X.IsMarked x) :=
  mem_coskStrat_iff k X.strat x

/-- For every `k : ℕ` and `X : StratSSet`, `(coskFunctor k).obj X` is `k`-trivial. -/
lemma isKTrivial_coskFunctor_obj (k : ℕ) (X : StratSSet.{u}) :
    IsKTrivial k ((coskFunctor k).obj X) :=
  fun _ hm x ↦ (isMarked_coskFunctor_obj_iff k X x).mpr
    ⟨by lia, fun hle ↦ absurd hm (not_lt_of_ge hle)⟩

/-- At `k = 0`, `0`-trivialization equips `X.obj` with its maximal (`sharp`) stratification. -/
lemma coskFunctor_zero_obj (X : StratSSet.{u}) : (coskFunctor 0).obj X = sharp.obj X.obj := by
  rw [coskFunctor_def, sharp_obj_def]; congr 1; ext n x
  rw [mem_coskStrat_iff, SSet.Stratification.top_eq_maximal, SSet.Stratification.mem_maximal_iff]
  cases n <;> simp

/-- Entire unit natural transformation `X ⟶ (coskFunctor k).obj X` ($X \to \mathrm{tr}_k X$). -/
@[expose]
def coskUnit (k : ℕ) : 𝟭 StratSSet.{u} ⟶ coskFunctor.{u} k where
  app X := Hom.mk (𝟙 X.obj) fun _ x hx ↦
    (isMarked_coskFunctor_obj_iff k X x).mpr ⟨X.strat.pos_of_mem hx, fun _ ↦ hx⟩
  naturality _ _ _ := hom_ext (by ext; rfl)

/-- The underlying simplicial map of `(coskUnit k).app X` is `𝟙 X.obj`. -/
@[simp, grind =] lemma coskUnit_app_map (k : ℕ) (X : StratSSet.{u}) :
    ((coskUnit k).app X).map = 𝟙 X.obj := rfl

/-- For every `k : ℕ` and `X : StratSSet`, the unit `(coskUnit k).app X` is entire. -/
lemma isEntire_coskUnit_app (k : ℕ) (X : StratSSet.{u}) : IsEntire ((coskUnit k).app X) :=
  (isEntire_iff _).mpr (inferInstanceAs (IsIso (𝟙 X.obj)))

/-- Idempotence natural isomorphism `coskFunctor k ⋙ coskFunctor k ≅ coskFunctor k`. -/
@[expose]
def coskIdempotentIso (k : ℕ) : coskFunctor.{u} k ⋙ coskFunctor.{u} k ≅ coskFunctor.{u} k :=
  NatIso.ofComponents (fun X ↦ isoMk (Iso.refl X.obj) (by
    change coskStrat k (coskStrat k X.strat) = (coskStrat k X.strat).comap (𝟙 X.obj)
    rw [SSet.Stratification.comap_id, coskStrat_idem])) (fun _ ↦ hom_ext (by ext; rfl))

/-- The underlying simplicial map of `(coskIdempotentIso k).hom.app X` is `𝟙 X.obj`. -/
@[simp, grind =] lemma coskIdempotentIso_hom_app_map (k : ℕ) (X : StratSSet.{u}) :
    ((coskIdempotentIso k).hom.app X).map = 𝟙 X.obj := rfl

/-- The underlying simplicial map of `(coskIdempotentIso k).inv.app X` is `𝟙 X.obj`. -/
@[simp, grind =] lemma coskIdempotentIso_inv_app_map (k : ℕ) (X : StratSSet.{u}) :
    ((coskIdempotentIso k).inv.app X).map = 𝟙 X.obj := rfl

/-- Canonical idempotent monad on `StratSSet` with underlying functor `coskFunctor k`. -/
@[expose, simps coe η μ] def coskMonad (k : ℕ) : CategoryTheory.Monad StratSSet.{u} where
  toFunctor := coskFunctor.{u} k
  η := coskUnit.{u} k
  μ := (coskIdempotentIso.{u} k).hom
  assoc _ := hom_ext (by ext; rfl)
  left_unit _ := hom_ext (by ext; rfl)
  right_unit _ := hom_ext (by ext; rfl)

/-- The multiplication `(coskMonad k).μ` is an isomorphism, witnessing idempotence. -/
instance isIso_coskMonad_μ (k : ℕ) : IsIso (coskMonad.{u} k).μ :=
  inferInstanceAs (IsIso (coskIdempotentIso.{u} k).hom)

/-- Equivalence `((truncFunctor k).obj X ⟶ Y) ≃ (X ⟶ (coskFunctor k).obj Y)`. -/
@[expose]
def truncCoskHomEquiv (k : ℕ) (X Y : StratSSet.{u}) :
    ((truncFunctor k).obj X ⟶ Y) ≃ (X ⟶ (coskFunctor k).obj Y) where
  toFun f := Hom.mk f.map fun _ x hx ↦
    (isMarked_coskFunctor_obj_iff k Y _).mpr ⟨X.strat.pos_of_mem hx, fun hle ↦
      f.map_marked ((isMarked_truncFunctor_obj_iff k X x).mpr
        ⟨X.strat.pos_of_mem hx, Or.inr ⟨hle, hx⟩⟩)⟩
  invFun g := Hom.mk g.map fun _ x hx ↦ ((isMarked_truncFunctor_obj_iff k X x).mp hx).2.elim
    (fun hdeg ↦ Y.isMarked_of_mem_degenerate (SSet.degenerate_app_apply hdeg g.map))
    (fun ⟨hle, h⟩ ↦ ((isMarked_coskFunctor_obj_iff k Y _).mp (g.map_marked h)).2 hle)
  left_inv _ := hom_ext rfl
  right_inv _ := hom_ext rfl

/-- The underlying simplicial map of `truncCoskHomEquiv k X Y f` is `f.map`. -/
@[simp, grind =] lemma truncCoskHomEquiv_apply_map (k : ℕ) {X Y : StratSSet.{u}}
    (f : (truncFunctor k).obj X ⟶ Y) : (truncCoskHomEquiv k X Y f).map = f.map := rfl

/-- The underlying simplicial map of `(truncCoskHomEquiv k X Y).symm g` is `g.map`. -/
@[simp, grind =] lemma truncCoskHomEquiv_symm_apply_map (k : ℕ) {X Y : StratSSet.{u}}
    (g : X ⟶ (coskFunctor k).obj Y) : ((truncCoskHomEquiv k X Y).symm g).map = g.map := rfl

/-- `truncFunctor k` is left adjoint to `coskFunctor k` ($\mathrm{sk}_k \dashv \mathrm{tr}_k$). -/
@[expose]
def truncCoskAdj (k : ℕ) : truncFunctor.{u} k ⊣ coskFunctor.{u} k :=
  Adjunction.mkOfHomEquiv {
    homEquiv := truncCoskHomEquiv k
    homEquiv_naturality_left_symm := fun _ _ ↦ hom_ext rfl
    homEquiv_naturality_right := fun _ _ ↦ hom_ext rfl }

/-- The hom-set equivalence of `truncCoskAdj k` at `(X, Y)` is `truncCoskHomEquiv k X Y`. -/
@[simp] lemma truncCoskAdj_homEquiv (k : ℕ) (X Y : StratSSet.{u}) :
    (truncCoskAdj k).homEquiv X Y = truncCoskHomEquiv k X Y := rfl

/-- Tower natural transformation `coskFunctor l ⟶ coskFunctor k` for `k ≤ l`. -/
@[expose]
def coskTowerNatTrans {k l : ℕ} (hkl : k ≤ l) : coskFunctor.{u} l ⟶ coskFunctor.{u} k where
  app X := Hom.mk (X := (coskFunctor l).obj X) (Y := (coskFunctor k).obj X) (𝟙 X.obj) fun _ x hx ↦
    (mem_coskStrat_iff k X.strat x).mpr ⟨((mem_coskStrat_iff l X.strat x).mp hx).1,
      fun hmk ↦ ((mem_coskStrat_iff l X.strat x).mp hx).2 (hmk.trans hkl)⟩
  naturality _ _ _ := hom_ext (by ext; rfl)

/-- The underlying simplicial map of `(coskTowerNatTrans hkl).app X` is `𝟙 X.obj`. -/
@[simp, grind =] lemma coskTowerNatTrans_app_map {k l : ℕ} (hkl : k ≤ l) (X : StratSSet.{u}) :
    ((coskTowerNatTrans hkl).app X).map = 𝟙 X.obj := rfl

/-- For `k ≤ l`, the comparison map `(coskTowerNatTrans hkl).app X` is an entire morphism. -/
lemma isEntire_coskTowerNatTrans_app {k l : ℕ} (hkl : k ≤ l) (X : StratSSet.{u}) :
    IsEntire ((coskTowerNatTrans hkl).app X) :=
  (isEntire_iff _).mpr (inferInstanceAs (IsIso (𝟙 X.obj)))

/-- The `k`-core subcomplex `coreSubcomplex k X` of `X.obj`, consisting of simplices all of whose
faces of dimension `m > k` are marked in `X`. -/
@[expose, simps] def coreSubcomplex (k : ℕ) (X : StratSSet.{u}) : X.obj.Subcomplex where
  obj d := {x : X.obj.obj d | ∀ (m : ℕ), k < m → ∀ (α : ⦋m⦌ ⟶ d.unop),
    X.IsMarked (X.obj.map α.op x)}
  map φ _ hx m hm α := by
    have hcomp := hx m hm (α ≫ φ.unop); rw [op_comp, Functor.map_comp_apply] at hcomp; exact hcomp

/-- At `k = 0`, the `0`-core subcomplex `coreSubcomplex 0 X` coincides with `thinSubcomplex X`. -/
lemma coreSubcomplex_zero (X : StratSSet.{u}) : coreSubcomplex 0 X = thinSubcomplex X := by
  ext d x; simp [Nat.pos_iff_ne_zero, Nat.one_le_iff_ne_zero]

/-- The `k`-core functor `coreFunctor k : StratSSet ⥤ StratSSet` ($\mathrm{core}_k$), restricting
`X` to `coreSubcomplex k X` with the regular pullback stratification from `X`. -/
@[expose, simps obj] def coreFunctor (k : ℕ) : StratSSet.{u} ⥤ StratSSet.{u} where
  obj X := ⟨(coreSubcomplex k X).toSSet, X.strat.comap (coreSubcomplex k X).ι⟩
  map {X _} f := Hom.mk (SSet.Subcomplex.lift ((coreSubcomplex k X).ι ≫ f.map) (by
      rintro d _ ⟨x, rfl⟩ m hm α; exact map_op_app_isMarked f α (x.2 m hm α)))
    (fun _ _ hx ↦ by
      rw [isMarked_iff, SSet.Stratification.mem_comap_iff] at hx ⊢; exact f.map_marked hx)
  map_id _ := hom_ext (by ext; rfl)
  map_comp _ _ := hom_ext (by ext; rfl)

/-- Definitional unfolding of `(coreFunctor k).obj X`. -/
lemma coreFunctor_def (k : ℕ) (X : StratSSet.{u}) :
    (coreFunctor k).obj X = ⟨(coreSubcomplex k X).toSSet, X.strat.comap (coreSubcomplex k X).ι⟩ :=
  rfl

/-- Naturality of the subcomplex inclusion `(coreSubcomplex k _).ι` with respect to
`(coreFunctor k).map f`. -/
@[simp, grind =, reassoc] lemma coreFunctor_map_ι (k : ℕ) {X Y : StratSSet.{u}} (f : X ⟶ Y) :
    ((coreFunctor k).map f).map ≫ (coreSubcomplex k Y).ι = (coreSubcomplex k X).ι ≫ f.map := rfl

/-- Evaluation of `(coreFunctor k).map f` agrees on underlying simplices with `f.map`. -/
@[simp, grind =] lemma coreFunctor_map_app_val (k : ℕ) {X Y : StratSSet.{u}} (f : X ⟶ Y)
    (d : SimplexCategoryᵒᵖ) (x : ((coreFunctor k).obj X).obj.obj d) :
    (((coreFunctor k).map f).map.app d x).val = f.map.app d x.val := rfl

/-- A simplex of `coreSubcomplex k X` is marked in `(coreFunctor k).obj X` iff its underlying
simplex is marked in `X`. -/
@[simp, grind =] lemma isMarked_coreFunctor_obj_iff (k : ℕ) (X : StratSSet.{u}) {n : ℕ}
    (x : (coreSubcomplex k X).toSSet _⦋n⦌) :
    ((coreFunctor k).obj X).IsMarked x ↔ X.IsMarked x.val := Iff.rfl

/-- For every `k : ℕ` and `X : StratSSet`, `(coreFunctor k).obj X` is `k`-trivial. -/
lemma isKTrivial_coreFunctor_obj (k : ℕ) (X : StratSSet.{u}) :
    IsKTrivial k ((coreFunctor k).obj X) := by
  intro m hm x; dsimp [coreFunctor] at x
  rw [isMarked_coreFunctor_obj_iff]; simpa using x.2 m hm (𝟙 ⦋m⦌)

/-- At `k = 0`, `(coreFunctor 0).obj X` coincides with `sharp.obj (thinCore.obj X)`. -/
lemma coreFunctor_zero_obj (X : StratSSet.{u}) :
    (coreFunctor 0).obj X = sharp.obj (thinCore.obj X) := by
  rw [coreFunctor_def, coreSubcomplex_zero, thinCore_def, sharp_obj_def]; congr 1; ext n x
  rw [SSet.Stratification.mem_comap_iff, SSet.Stratification.top_eq_maximal,
    SSet.Stratification.mem_maximal_iff]
  cases n with
  | zero => simp
  | succ n => simpa using x.2 (n + 1) (Nat.succ_pos n) (𝟙 ⦋n + 1⦌)

/-- Underlying simplicial set identity `forget.obj ((coreFunctor 0).obj X) = thinCore.obj X`. -/
lemma forget_coreFunctor_zero_obj (X : StratSSet.{u}) :
    forget.obj ((coreFunctor 0).obj X) = thinCore.obj X :=
  congrArg forget.obj (coreFunctor_zero_obj X)

/-- Equivalence `((coskFunctor k).obj X ⟶ Y) ≃ (X ⟶ (coreFunctor k).obj Y)`. -/
@[expose]
def coskCoreHomEquiv (k : ℕ) (X Y : StratSSet.{u}) :
    ((coskFunctor k).obj X ⟶ Y) ≃ (X ⟶ (coreFunctor k).obj Y) where
  toFun f := Hom.mk (SSet.Subcomplex.lift f.map (by
      rintro d _ ⟨x, rfl⟩ m hm α
      exact map_op_app_isMarked f α ((isMarked_coskFunctor_obj_iff k X (X.obj.map α.op x)).mpr
        ⟨by lia, fun hle ↦ absurd hm (not_lt_of_ge hle)⟩)))
    (fun _ x hx ↦ (isMarked_coreFunctor_obj_iff k Y _).mpr
      (f.map_marked ((isMarked_coskFunctor_obj_iff k X x).mpr ⟨X.strat.pos_of_mem hx, fun _ ↦ hx⟩)))
  invFun g := Hom.mk (g.map ≫ (coreSubcomplex k Y).ι) fun m x hx ↦ by
    dsimp [coskFunctor] at x; rw [isMarked_coskFunctor_obj_iff] at hx
    by_cases hle : m ≤ k
    · exact g.map_marked (hx.2 hle)
    · let gx : (coreSubcomplex k Y).toSSet _⦋m⦌ := g.map.app (op ⦋m⦌) x
      have hprop := gx.2 m (not_le.mp hle) (𝟙 ⦋m⦌)
      rw [op_id, CategoryTheory.Functor.map_id, types_id_apply] at hprop; exact hprop
  left_inv _ := hom_ext rfl
  right_inv _ := hom_ext (by ext; rfl)

/-- Composing `(coskCoreHomEquiv k X Y f).map` with `(coreSubcomplex k Y).ι` recovers `f.map`. -/
@[simp, grind =, reassoc] lemma coskCoreHomEquiv_apply_map_ι (k : ℕ) {X Y : StratSSet.{u}}
    (f : (coskFunctor k).obj X ⟶ Y) :
    (coskCoreHomEquiv k X Y f).map ≫ (coreSubcomplex k Y).ι = f.map := rfl

/-- Evaluation of `(coskCoreHomEquiv k X Y f).map` agrees on underlying simplices with `f.map`. -/
@[simp, grind =] lemma coskCoreHomEquiv_apply_map_app_val (k : ℕ) {X Y : StratSSet.{u}}
    (f : (coskFunctor k).obj X ⟶ Y) (d : SimplexCategoryᵒᵖ) (x : X.obj.obj d) :
    ((coskCoreHomEquiv k X Y f).map.app d x).val = f.map.app d x := rfl

/-- The underlying simplicial map of `(coskCoreHomEquiv k X Y).symm g` is
`g.map ≫ (coreSubcomplex k Y).ι`. -/
@[simp, grind =] lemma coskCoreHomEquiv_symm_map (k : ℕ) {X Y : StratSSet.{u}}
    (g : X ⟶ (coreFunctor k).obj Y) :
    ((coskCoreHomEquiv k X Y).symm g).map = g.map ≫ (coreSubcomplex k Y).ι := rfl

/-- `coskFunctor k` is left adjoint to `coreFunctor k` ($\mathrm{tr}_k \dashv \mathrm{core}_k$). -/
@[expose]
def coskCoreAdj (k : ℕ) : coskFunctor.{u} k ⊣ coreFunctor.{u} k :=
  Adjunction.mkOfHomEquiv {
    homEquiv := coskCoreHomEquiv k
    homEquiv_naturality_left_symm := fun _ _ ↦ hom_ext (by ext; rfl)
    homEquiv_naturality_right := fun _ _ ↦ hom_ext (by ext; rfl) }

/-- The hom-set equivalence of `coskCoreAdj k` at `(X, Y)` is `coskCoreHomEquiv k X Y`. -/
@[simp] lemma coskCoreAdj_homEquiv (k : ℕ) (X Y : StratSSet.{u}) :
    (coskCoreAdj k).homEquiv X Y = coskCoreHomEquiv k X Y := rfl

/-- Regular counit natural transformation `(coreFunctor k).obj X ⟶ X`
($\mathrm{core}_k X \hookrightarrow X$). -/
@[expose]
def coreCounit (k : ℕ) : coreFunctor.{u} k ⟶ 𝟭 StratSSet.{u} where
  app X := ⟨(coreSubcomplex k X).ι, le_rfl⟩
  naturality _ _ f := hom_ext (coreFunctor_map_ι k f)

/-- Definitional unfolding of `(coreCounit k).app X`. -/
lemma coreCounit_def (k : ℕ) (X : StratSSet.{u}) :
    (coreCounit k).app X = ⟨(coreSubcomplex k X).ι, le_rfl⟩ := rfl

/-- The underlying simplicial map of `(coreCounit k).app X` is `(coreSubcomplex k X).ι`. -/
@[simp, grind =] lemma coreCounit_app_map (k : ℕ) (X : StratSSet.{u}) :
    ((coreCounit k).app X).map = (coreSubcomplex k X).ι := rfl

/-- For every `k : ℕ` and `X : StratSSet`, the counit `(coreCounit k).app X` is regular. -/
lemma isRegular_coreCounit_app (k : ℕ) (X : StratSSet.{u}) : IsRegular ((coreCounit k).app X) :=
  (isRegular_iff _).mpr fun _ _ ↦ Iff.rfl

/-- For every `k : ℕ` and `X : StratSSet`, the counit `(coreCounit k).app X` is a monomorphism. -/
instance mono_coreCounit_app (k : ℕ) (X : StratSSet.{u}) : Mono ((coreCounit k).app X) :=
  forget.mono_of_mono_map (inferInstanceAs (Mono (coreSubcomplex k X).ι))

/-- Tower natural transformation `coreFunctor k ⟶ coreFunctor l` for `k ≤ l`. -/
@[expose]
def coreTowerNatTrans {k l : ℕ} (hkl : k ≤ l) : coreFunctor.{u} k ⟶ coreFunctor.{u} l where
  app X := Hom.mk
    (SSet.Subcomplex.lift (coreSubcomplex k X).ι (by
      rintro d _ ⟨x, rfl⟩ m hlm α; exact x.2 m (lt_of_le_of_lt hkl hlm) α))
    (fun _ _ hx ↦ hx)
  naturality _ _ _ := hom_ext (by ext; rfl)

/-- Composing `((coreTowerNatTrans hkl).app X).map` with `(coreSubcomplex l X).ι` yields
`(coreSubcomplex k X).ι`. -/
@[simp, grind =, reassoc] lemma coreTowerNatTrans_app_map_ι {k l : ℕ} (hkl : k ≤ l)
    (X : StratSSet.{u}) :
    ((coreTowerNatTrans hkl).app X).map ≫ (coreSubcomplex l X).ι = (coreSubcomplex k X).ι := rfl

/-- Evaluation of `(coreTowerNatTrans hkl).app X` acts as the identity on underlying simplices. -/
@[simp, grind =] lemma coreTowerNatTrans_app_map_app_val {k l : ℕ} (hkl : k ≤ l)
    (X : StratSSet.{u}) (d : SimplexCategoryᵒᵖ) (x : ((coreFunctor k).obj X).obj.obj d) :
    (((coreTowerNatTrans hkl).app X).map.app d x).val = x.val := rfl

/-- For `k ≤ l`, the comparison inclusion `(coreTowerNatTrans hkl).app X` is a regular morphism. -/
lemma isRegular_coreTowerNatTrans_app {k l : ℕ} (hkl : k ≤ l) (X : StratSSet.{u}) :
    IsRegular ((coreTowerNatTrans hkl).app X) := by
  have hcomp : (coreTowerNatTrans hkl).app X ≫ (coreCounit l).app X = (coreCounit k).app X :=
    hom_ext (coreTowerNatTrans_app_map_ι hkl X)
  exact isRegular_of_comp (hcomp.symm ▸ isRegular_coreCounit_app k X)

/-- For `k ≤ l`, the comparison inclusion `(coreTowerNatTrans hkl).app X` is a monomorphism. -/
instance mono_coreTowerNatTrans_app {k l : ℕ} (hkl : k ≤ l) (X : StratSSet.{u}) :
    Mono ((coreTowerNatTrans.{u} hkl).app X) := by
  have hcomp : (coreTowerNatTrans hkl).app X ≫ (coreCounit l).app X = (coreCounit k).app X :=
    hom_ext (coreTowerNatTrans_app_map_ι hkl X)
  have : Mono ((coreTowerNatTrans hkl).app X ≫ (coreCounit l).app X) :=
    hcomp ▸ mono_coreCounit_app k X
  exact mono_of_mono ((coreTowerNatTrans hkl).app X) ((coreCounit l).app X)

/-- A stratified simplicial set `X` is `k`-trivial if and only if `X = (coskFunctor k).obj X`. -/
lemma isKTrivial_iff_eq_coskFunctor (k : ℕ) (X : StratSSet.{u}) :
    IsKTrivial k X ↔ X = (coskFunctor k).obj X := by
  rcases X with ⟨_, strat⟩
  refine ⟨fun h ↦ ?_, fun h _ hm x ↦ ?_⟩
  · congr; ext n x; rw [mem_coskStrat_iff]
    exact ⟨fun hx ↦ ⟨strat.pos_of_mem hx, fun _ ↦ hx⟩,
      fun ⟨_, hnk⟩ ↦ if hle : n ≤ k then hnk hle else h (not_le.mp hle) x⟩
  · have hstrat : strat = coskStrat k strat := by injection h
    rw [isMarked_iff, mk_strat, hstrat, mem_coskStrat_iff]
    exact ⟨by lia, fun hle ↦ absurd hm (not_lt_of_ge hle)⟩

/-- A stratified simplicial set `X` is `0`-trivial if and only if `X = sharp.obj X.obj`. -/
lemma isZeroTrivial_iff_eq_sharp (X : StratSSet.{u}) : IsKTrivial 0 X ↔ X = sharp.obj X.obj :=
  (isKTrivial_iff_eq_coskFunctor 0 X).trans (by rw [coskFunctor_zero_obj])

/-- `X` is `k`-trivial if and only if the unit `X ⟶ (coskFunctor k).obj X` is an isomorphism. -/
lemma isKTrivial_iff_isIso_coskUnit (k : ℕ) (X : StratSSet.{u}) :
    IsKTrivial k X ↔ IsIso ((coskUnit k).app X) := by
  rw [isIso_iff_isRegular_and_isEntire]
  refine ⟨fun h ↦ ⟨?_, isEntire_coskUnit_app k X⟩, fun ⟨hreg, _⟩ m hm x ↦
    ((isRegular_iff _).mp hreg m x).mpr (isKTrivial_coskFunctor_obj k X hm x)⟩
  rw [isRegular_iff]; intro m x
  change X.IsMarked x ↔ ((coskFunctor k).obj X).IsMarked x
  rw [isMarked_coskFunctor_obj_iff]
  exact ⟨fun hx ↦ ⟨X.strat.pos_of_mem hx, fun _ ↦ hx⟩,
    fun ⟨_, hmk⟩ ↦ if hle : m ≤ k then hmk hle else h (not_le.mp hle) x⟩

/-- `X` is `k`-trivial if and only if the counit `(coreFunctor k).obj X ⟶ X` is an isomorphism. -/
lemma isKTrivial_iff_isIso_coreCounit (k : ℕ) (X : StratSSet.{u}) :
    IsKTrivial k X ↔ IsIso ((coreCounit k).app X) := by
  rw [isIso_iff_isRegular_and_isEntire]
  refine ⟨fun h ↦ ⟨isRegular_coreCounit_app k X, ?_⟩, fun ⟨_, hent⟩ m hm x ↦ ?_⟩
  · rw [isEntire_iff]
    have htop : coreSubcomplex k X = ⊤ := by
      ext ⟨d⟩ x
      simp only [coreSubcomplex_obj, Set.mem_ofPred_eq, Subfunctor.top_obj, Set.mem_univ, iff_true]
      exact fun _ hm α ↦ h hm (X.obj.map α.op x)
    change IsIso (coreSubcomplex k X).ι; rw [htop]; infer_instance
  · have : IsIso ((coreCounit k).app X).map := (isEntire_iff _).mp hent
    obtain ⟨y, rfl⟩ :=
      (ConcreteCategory.bijective_of_isIso (((coreCounit k).app X).map.app (op ⦋m⦌))).2 x
    exact ((coreCounit k).app X).map_marked (isKTrivial_coreFunctor_obj k X hm y)

/-- The counit `(coreFunctor k).obj ((coreFunctor k).obj X) ⟶ (coreFunctor k).obj X` is `IsIso`. -/
instance isIso_coreCounit_app_coreFunctor_obj (k : ℕ) (X : StratSSet.{u}) :
    IsIso ((coreCounit k).app ((coreFunctor k).obj X)) :=
  (isKTrivial_iff_isIso_coreCounit k ((coreFunctor k).obj X)).mp (isKTrivial_coreFunctor_obj k X)

/-- Naturality identity `(coreFunctor k).map ((coreCounit k).app X) = (coreCounit k).app _`. -/
lemma coreFunctor_map_coreCounit_app (k : ℕ) (X : StratSSet.{u}) :
    (coreFunctor k).map ((coreCounit k).app X) = (coreCounit k).app ((coreFunctor k).obj X) := by
  rw [← cancel_mono ((coreCounit k).app X)]
  simpa only [Functor.id_obj, Functor.id_map] using (coreCounit k).naturality ((coreCounit k).app X)

/-- Idempotence natural isomorphism `coreFunctor k ⋙ coreFunctor k ≅ coreFunctor k`. -/
@[expose]
noncomputable def coreIdempotentIso (k : ℕ) :
    coreFunctor.{u} k ⋙ coreFunctor.{u} k ≅ coreFunctor.{u} k :=
  NatIso.ofComponents (fun X ↦ asIso ((coreCounit k).app ((coreFunctor k).obj X)))
    (fun f ↦ (coreCounit k).naturality ((coreFunctor k).map f))

/-- Component of `(coreIdempotentIso k).hom` at `X` is `(coreCounit k).app ((coreFunctor k).obj X)`.
-/
@[simp, grind =] lemma coreIdempotentIso_hom_app (k : ℕ) (X : StratSSet.{u}) :
    (coreIdempotentIso k).hom.app X = (coreCounit k).app ((coreFunctor k).obj X) := rfl

/-- Canonical idempotent comonad on `StratSSet` with underlying functor `coreFunctor k`. -/
@[expose, simps coe ε δ] noncomputable def coreComonad (k : ℕ) : Comonad StratSSet.{u} where
  toFunctor := coreFunctor.{u} k
  ε := coreCounit.{u} k
  δ := (coreIdempotentIso.{u} k).inv
  coassoc X := by
    rw [← cancel_mono ((coreIdempotentIso k).hom.app ((coreFunctor k).obj X))]
    have h1 : (coreIdempotentIso k).hom.app ((coreFunctor k).obj X) =
        (coreFunctor k).map ((coreIdempotentIso k).hom.app X) := by
      rw [coreIdempotentIso_hom_app, coreIdempotentIso_hom_app, coreFunctor_map_coreCounit_app]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, h1,
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  left_counit X := (coreIdempotentIso k).inv_hom_id_app X
  right_counit X := by
    rw [coreFunctor_map_coreCounit_app]; exact (coreIdempotentIso k).inv_hom_id_app X

/-- The comultiplication `(coreComonad k).δ` is an isomorphism, witnessing idempotence. -/
instance isIso_coreComonad_δ (k : ℕ) : IsIso (coreComonad.{u} k).δ :=
  inferInstanceAs (IsIso (coreIdempotentIso.{u} k).inv)

/-- Above-`k`-marked `n`-simplex `(Δ[n])_{> k}`, marking all simplices of dimension `> k` and
positive-dimensional degeneracies. -/
@[expose, simps] def aboveDimMarkedSimplex (k n : ℕ) : StratSSet.{u} where
  obj := Δ[n]
  strat := SSet.Stratification.ofSets fun m ↦ if k < m then Set.univ else ∅

/-- Definitional unfolding of `aboveDimMarkedSimplex k n`. -/
lemma aboveDimMarkedSimplex_def (k n : ℕ) :
    aboveDimMarkedSimplex.{u} k n =
      ⟨Δ[n], SSet.Stratification.ofSets fun m ↦ if k < m then Set.univ else ∅⟩ := rfl

/-- An `m`-simplex of `Δ[n]` is marked in `aboveDimMarkedSimplex k n` iff `1 ≤ m` and either it is
degenerate or `k < m`. -/
@[grind =] lemma isMarked_aboveDimMarkedSimplex_iff (k n : ℕ) {m : ℕ} (x : Δ[n] _⦋m⦌) :
    (aboveDimMarkedSimplex.{u} k n).IsMarked x ↔ 1 ≤ m ∧ (x ∈ Δ[n].degenerate m ∨ k < m) := by
  dsimp [aboveDimMarkedSimplex]
  rw [isMarked_iff, mk_strat, SSet.Stratification.mem_ofSets_iff]; split_ifs with h <;> simp [h]

/-- Identification `(Δ[n])_{> k} = (coskFunctor k).obj (flat.obj Δ[n])`. -/
lemma aboveDimMarkedSimplex_eq_coskFunctor_flat (k n : ℕ) :
    aboveDimMarkedSimplex.{u} k n = (coskFunctor.{u} k).obj (flat.{u}.obj Δ[n]) := by
  rw [aboveDimMarkedSimplex_def, coskFunctor_def, flat_obj_def]; congr 1; ext m x
  rw [SSet.Stratification.mem_ofSets_iff, mem_coskStrat_iff, mk_strat,
    SSet.Stratification.bot_eq_minimal, SSet.Stratification.mem_minimal_iff]
  by_cases hkm : k < m
  · simp [hkm, not_le.mpr hkm]
  · simp [hkm, not_lt.mp hkm]

/-- Entire `k`-triviality extension `Δ[n]^♭ ⟶ (Δ[n])_{> k}` in `StratSSet`. -/
@[expose]
def flatToAboveDimMarkedSimplex (k n : ℕ) :
    flat.{u}.obj Δ[n] ⟶ aboveDimMarkedSimplex.{u} k n := ⟨𝟙 Δ[n], bot_le⟩

/-- The underlying simplicial map of `flatToAboveDimMarkedSimplex k n` is `𝟙 Δ[n]`. -/
@[simp, grind =] lemma flatToAboveDimMarkedSimplex_map (k n : ℕ) :
    (flatToAboveDimMarkedSimplex.{u} k n).map = 𝟙 Δ[n] := rfl

/-- For all `k, n : ℕ`, `flatToAboveDimMarkedSimplex k n` is an entire morphism. -/
lemma isEntire_flatToAboveDimMarkedSimplex (k n : ℕ) :
    IsEntire (flatToAboveDimMarkedSimplex.{u} k n) :=
  (isEntire_iff _).mpr (inferInstanceAs (IsIso (𝟙 (Δ[n] : SSet.{u}))))

/-- Entire inclusion `(Δ[n])_{> k} ⟶ Δ[n]^♯` into the maximally stratified `n`-simplex. -/
@[expose]
def trivialityExtension (k n : ℕ) : aboveDimMarkedSimplex.{u} k n ⟶ sharp.{u}.obj Δ[n] :=
  Hom.mk (𝟙 Δ[n]) fun _ _ hx ↦
    (isMarked_sharp_iff Δ[n] _).mpr ((aboveDimMarkedSimplex k n).strat.pos_of_mem hx)

/-- The underlying simplicial map of `trivialityExtension k n` is `𝟙 Δ[n]`. -/
@[simp, grind =] lemma trivialityExtension_map (k n : ℕ) :
    (trivialityExtension.{u} k n).map = 𝟙 Δ[n] := rfl

/-- For all `k, n : ℕ`, `trivialityExtension k n` is an entire morphism. -/
lemma isEntire_trivialityExtension (k n : ℕ) : IsEntire (trivialityExtension.{u} k n) :=
  (isEntire_iff _).mpr (inferInstanceAs (IsIso (𝟙 (Δ[n] : SSet.{u}))))

/-- Entire full-marking inclusion `Δ[n]^♭ ⟶ Δ[n]^♯` in `StratSSet`. -/
@[expose]
def flatToSharpSimplex (n : ℕ) : flat.{u}.obj Δ[n] ⟶ sharp.{u}.obj Δ[n] := ⟨𝟙 Δ[n], bot_le⟩

/-- The underlying simplicial map of `flatToSharpSimplex n` is `𝟙 Δ[n]`. -/
@[simp, grind =] lemma flatToSharpSimplex_map (n : ℕ) :
    (flatToSharpSimplex.{u} n).map = 𝟙 Δ[n] := rfl

/-- For every `n : ℕ`, `flatToSharpSimplex n` is an entire morphism. -/
lemma isEntire_flatToSharpSimplex (n : ℕ) : IsEntire (flatToSharpSimplex.{u} n) :=
  (isEntire_iff _).mpr (inferInstanceAs (IsIso (𝟙 (Δ[n] : SSet.{u}))))

/-- Factoring `flatToSharpSimplex n` through `aboveDimMarkedSimplex k n`. -/
@[simp, grind =, reassoc] lemma flatToAboveDimMarkedSimplex_comp_trivialityExtension (k n : ℕ) :
    flatToAboveDimMarkedSimplex.{u} k n ≫ trivialityExtension.{u} k n = flatToSharpSimplex.{u} n :=
  hom_ext (Category.id_comp (𝟙 Δ[n]))

/-- The `1`-trivial stratification `natStrat X` on `X`, marking degeneracies in dimension `1` and
all simplices in dimensions `m ≥ 2`. -/
@[expose]
def natStrat (X : SSet.{u}) : SSet.Stratification X :=
  SSet.Stratification.ofSets fun m ↦ if 2 ≤ m then Set.univ else ∅

/-- Definitional unfolding of `natStrat X`. -/
lemma natStrat_def (X : SSet.{u}) :
    natStrat X = SSet.Stratification.ofSets fun m ↦ if 2 ≤ m then Set.univ else ∅ := rfl

/-- An `m`-simplex of `X` belongs to `natStrat X` iff `1 ≤ m` and either it is degenerate or
`2 ≤ m`. -/
@[grind =] lemma mem_natStrat_iff {X : SSet.{u}} {m : ℕ} (x : X _⦋m⦌) :
    (natStrat X).Mem x ↔ 1 ≤ m ∧ (x ∈ X.degenerate m ∨ 2 ≤ m) := by
  rw [natStrat_def, SSet.Stratification.mem_ofSets_iff]; split_ifs with h <;> simp [h]

/-- The `1`-trivial envelope `oneTrivialEnvelope X` equipping `X` with `natStrat X`. -/
@[expose, simps] def oneTrivialEnvelope (X : SSet.{u}) : StratSSet.{u} where
  obj := X
  strat := natStrat X

/-- Definitional unfolding of `oneTrivialEnvelope X`. -/
lemma oneTrivialEnvelope_def (X : SSet.{u}) : oneTrivialEnvelope X = ⟨X, natStrat X⟩ := rfl

/-- An `m`-simplex of `X` is marked in `oneTrivialEnvelope X` iff `1 ≤ m` and either it is
degenerate or `2 ≤ m`. -/
@[grind =] lemma isMarked_oneTrivialEnvelope_iff (X : SSet.{u}) {m : ℕ} (x : X _⦋m⦌) :
    (oneTrivialEnvelope X).IsMarked x ↔ 1 ≤ m ∧ (x ∈ X.degenerate m ∨ 2 ≤ m) := mem_natStrat_iff x

/-- For every simplicial set `X`, `oneTrivialEnvelope X` is `1`-trivial. -/
lemma isOneTrivial_oneTrivialEnvelope (X : SSet.{u}) : IsKTrivial 1 (oneTrivialEnvelope X) :=
  fun _ hm x ↦ (isMarked_oneTrivialEnvelope_iff X x).mpr ⟨by lia, Or.inr hm⟩

/-- Identification `oneTrivialEnvelope X = (coskFunctor 1).obj (flat.obj X)`. -/
lemma oneTrivialEnvelope_eq_coskFunctor_one_flat (X : SSet.{u}) :
    oneTrivialEnvelope X = (coskFunctor 1).obj (flat.obj X) := by
  rw [oneTrivialEnvelope_def, coskFunctor_def, flat_obj_def]; congr 1; ext m x
  rw [mem_natStrat_iff, mem_coskStrat_iff, mk_strat,
    SSet.Stratification.bot_eq_minimal, SSet.Stratification.mem_minimal_iff]
  by_cases h2 : 2 ≤ m
  · simp [h2, show ¬ m ≤ 1 by lia]
  · simp [h2, show m ≤ 1 by lia]

/-- The maximally stratified `0`-simplex `Δ[0]^♯` is terminal in `StratSSet`. -/
def isTerminalSharpStdSimplexZero : Limits.IsTerminal (sharp.{u}.obj Δ[0]) :=
  Limits.IsTerminal.ofUniqueHom
    (fun X ↦ sharpHomEquiv X Δ[0] (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))
    (fun _ _ ↦ hom_ext <| by ext ⟨_⟩; exact SSet.stdSimplex.objEquiv.injective (by ext; simp))

/-- `(Δ[0])^♭` (`flat.obj Δ[0]`) is terminal in `StratSSet`. -/
def isTerminalFlatStdSimplexZero : Limits.IsTerminal (flat.{u}.obj Δ[0]) :=
  Limits.IsTerminal.ofIso isTerminalSharpStdSimplexZero stdSimplexZeroFlatIsoSharp.symm

private lemma isMarked_of_rlp_entire_simplex {m : ℕ} {M X : StratSSet.{u}} (u : flat.obj Δ[m] ⟶ M)
    (hid : ∃ z : M.obj _⦋m⦌, M.IsMarked z ∧ u.map.app (op ⦋m⦌) (SSet.yonedaEquiv (𝟙 Δ[m])) = z)
    (hrlp : HasLiftingProperty u (isTerminalSharpStdSimplexZero.from X)) (x : X.obj _⦋m⦌) :
    X.IsMarked x := by
  obtain ⟨z, hz, huz⟩ := hid
  let sq : CommSq ((flatHomEquiv Δ[m] X).symm (SSet.yonedaEquiv.symm x)) u
      (isTerminalSharpStdSimplexZero.from X) (isTerminalSharpStdSimplexZero.from M) :=
    ⟨isTerminalSharpStdSimplexZero.hom_ext _ _⟩
  have hfac := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Hom.map sq.fac_left) (op ⦋m⦌)) (SSet.yonedaEquiv (𝟙 Δ[m]))
  have happ : sq.lift.map.app (op ⦋m⦌) z = x := by
    rw [← huz]; exact hfac.trans (SSet.yonedaEquiv_symm_app_id x)
  exact happ ▸ sq.lift.map_marked hz

/-- `X` is `k`-trivial iff for every terminal object `T` in `StratSSet` and every `m : ℕ`, `X ⟶ T`
has the right lifting property against `flatToAboveDimMarkedSimplex k m : Δ[m]^♭ ⟶ (Δ[m])_{> k}`. -/
lemma isKTrivial_iff_rlp_flatToAboveDimMarkedSimplex (k : ℕ) (X : StratSSet.{u}) :
    IsKTrivial k X ↔ ∀ ⦃T : StratSSet.{u}⦄ (hT : Limits.IsTerminal T) (m : ℕ),
      HasLiftingProperty (flatToAboveDimMarkedSimplex k m) (hT.from X) := by
  refine ⟨fun hX _ hT m ↦ ⟨fun {f _} _ ↦ ⟨⟨{
    l := Hom.mk f.map fun _ _ hz ↦ ?_, fac_left := hom_ext (Category.id_comp f.map),
    fac_right := hT.hom_ext _ _ }⟩⟩⟩, fun hrlp m hm x ↦
      isMarked_of_rlp_entire_simplex (flatToAboveDimMarkedSimplex k m) ⟨SSet.yonedaEquiv (𝟙 Δ[m]),
        (isMarked_aboveDimMarkedSimplex_iff k m _).mpr ⟨by lia, Or.inr hm⟩, rfl⟩
        (hrlp isTerminalSharpStdSimplexZero m) x⟩
  exact ((isMarked_aboveDimMarkedSimplex_iff k m _).mp hz).2.elim
    (fun hdeg ↦ X.isMarked_of_mem_degenerate (SSet.degenerate_app_apply hdeg f.map))
    (fun hkd ↦ hX hkd _)

/-- Restricted-dimension variant: `X` is `k`-trivial iff `X ⟶ T` has the right lifting property
against `flatToAboveDimMarkedSimplex k m` for every terminal `T` and every `m > k`. -/
lemma isKTrivial_iff_rlp_flatToAboveDimMarkedSimplex_gt (k : ℕ) (X : StratSSet.{u}) :
    IsKTrivial k X ↔ ∀ ⦃T : StratSSet.{u}⦄ (hT : Limits.IsTerminal T) ⦃m : ℕ⦄, k < m →
      HasLiftingProperty (flatToAboveDimMarkedSimplex k m) (hT.from X) :=
  ⟨fun hX _ hT m _ ↦ (isKTrivial_iff_rlp_flatToAboveDimMarkedSimplex k X).mp hX hT m,
   fun hrlp m hm x ↦ isMarked_of_rlp_entire_simplex (flatToAboveDimMarkedSimplex k m)
     ⟨SSet.yonedaEquiv (𝟙 Δ[m]),
       (isMarked_aboveDimMarkedSimplex_iff k m _).mpr ⟨by lia, Or.inr hm⟩, rfl⟩
     (hrlp isTerminalSharpStdSimplexZero hm) x⟩

/-- `X` is `k`-trivial iff for every terminal object `T` in `StratSSet` and every `m > k`, `X ⟶ T`
has the right lifting property against `flatToTopMarkedInclusion m : Δ[m]^♭ ⟶ Δ[m]_t`. -/
lemma isKTrivial_iff_rlp_flatToTopMarkedInclusion (k : ℕ) (X : StratSSet.{u}) :
    IsKTrivial k X ↔ ∀ ⦃T : StratSSet.{u}⦄ (hT : Limits.IsTerminal T) ⦃m : ℕ⦄, k < m →
      HasLiftingProperty (flatToTopMarkedInclusion m) (hT.from X) := by
  refine ⟨fun hX _ hT m hm ↦ ⟨fun {f _} _ ↦ ⟨⟨{
    l := Hom.mk f.map fun d _ hz ↦ ?_, fac_left := hom_ext (Category.id_comp f.map),
    fac_right := hT.hom_ext _ _ }⟩⟩⟩, fun hrlp m hm x ↦
      isMarked_of_rlp_entire_simplex (flatToTopMarkedInclusion m) ⟨SSet.yonedaEquiv (𝟙 Δ[m]),
        (isMarked_topMarkedSimplex_iff m _).mpr ⟨by lia, Or.inr Function.bijective_id⟩, rfl⟩
        (hrlp isTerminalSharpStdSimplexZero hm) x⟩
  rcases (isMarked_topMarkedSimplex_iff m _).mp hz with ⟨_, hdeg | hbij⟩
  · exact X.isMarked_of_mem_degenerate (SSet.degenerate_app_apply hdeg f.map)
  · have hcard := Fintype.card_of_bijective hbij
    simp only [Fintype.card_fin] at hcard; obtain rfl : d = m := by lia
    exact hX hm _

private lemma mem_degenerate_one_iff {K : SSet.{u}} (e : K _⦋1⦌) :
    e ∈ K.degenerate 1 ↔ ∃ x : K _⦋0⦌, K.σ 0 x = e := by
  simp [SSet.degenerate_eq_iUnion_range_σ]

private lemma markedSSet_mk_eq {K : SSet.{u}} {M₁ M₂ : Set (K _⦋1⦌)}
    {h₁ : ∀ x, K.σ 0 x ∈ M₁} {h₂ : ∀ x, K.σ 0 x ∈ M₂} (hM : M₁ = M₂) :
    TauCeti.MarkedSSet.mk K M₁ h₁ = TauCeti.MarkedSSet.mk K M₂ h₂ := by subst hM; rfl

private lemma stratSSet_functor_ext {C : Type*} [Category* C] {F G : C ⥤ StratSSet.{u}}
    (K : C → SSet.{u}) (hF : ∀ X, (F.obj X).obj = K X) (hG : ∀ X, (G.obj X).obj = K X)
    (hobj : ∀ X, F.obj X = G.obj X) (hmap : ∀ {X Y : C} (f : X ⟶ Y),
      eqToHom (hF X).symm ≫ (F.map f).map ≫ eqToHom (hF Y) =
        eqToHom (hG X).symm ≫ (G.map f).map ≫ eqToHom (hG Y)) : F = G := by
  refine CategoryTheory.Functor.ext hobj fun X Y f ↦ hom_ext ?_
  rw [← cancel_epi (eqToHom (hF X).symm), ← cancel_mono (eqToHom (hF Y))]
  have key : ∀ {A A' B B' : StratSSet.{u}} (h₁ : A = A') (h₂ : B' = B) (g : A' ⟶ B'),
      (eqToHom h₁ ≫ g ≫ eqToHom h₂).map =
        eqToHom (congrArg StratSSet.obj h₁) ≫ g.map ≫ eqToHom (congrArg StratSSet.obj h₂) := by
    rintro A _ B _ rfl rfl g; simp
  rw [key]; simpa [Category.assoc] using hmap f

/-- Canonical `1`-trivial stratification on `K` associated to `M ⊆ K _⦋1⦌` containing `K.σ 0`. -/
@[expose]
def markedStrat {K : SSet.{u}} (M : Set (K _⦋1⦌)) (hσ : ∀ x : K _⦋0⦌, K.σ 0 x ∈ M) :
    SSet.Stratification K :=
  ⟨fun | 0 => ∅ | 1 => M | _ + 2 => Set.univ, ⟨rfl, fun
    | 1, _, e, hdeg => by obtain ⟨x, rfl⟩ := (mem_degenerate_one_iff e).mp hdeg; exact hσ x
    | _ + 2, _, _, _ => Set.mem_univ _⟩⟩

/-- In `markedStrat M hσ`, the degree-`1` marked set is `M`. -/
@[simp] lemma markedStrat_val_one {K : SSet.{u}} (M : Set (K _⦋1⦌))
    (hσ : ∀ x : K _⦋0⦌, K.σ 0 x ∈ M) : (markedStrat M hσ).val 1 = M := rfl

/-- In `markedStrat M hσ`, all simplices of degree `m + 2` are marked (`Set.univ`). -/
@[simp] lemma markedStrat_val_add_two {K : SSet.{u}} (M : Set (K _⦋1⦌))
    (hσ : ∀ x : K _⦋0⦌, K.σ 0 x ∈ M) (m : ℕ) : (markedStrat M hσ).val (m + 2) = Set.univ := rfl

/-- Edge-marking functor `toMarkedSSet : StratSSet ⥤ TauCeti.MarkedSSet` (`M`) retaining marked
`1`-simplices. -/
@[expose, simps obj_toSSet map_hom]
def toMarkedSSet : StratSSet.{u} ⥤ TauCeti.MarkedSSet.{u} where
  obj X := { toSSet := X.obj, marked := X.strat.val 1, σ_mem_marked := fun x ↦ X.isMarked_σ 0 x }
  map f := ⟨f.map, fun _ he ↦ f.map_marked he⟩

/-- Definitional unfolding of `toMarkedSSet.obj X`. -/
lemma toMarkedSSet_obj_def (X : StratSSet.{u}) :
    toMarkedSSet.obj X = ⟨X.obj, X.strat.val 1, fun x ↦ X.isMarked_σ 0 x⟩ := rfl

/-- A `1`-simplex belongs to `(toMarkedSSet.obj X).marked` iff it is marked in `X`. -/
@[simp, grind =] lemma mem_toMarkedSSet_marked_iff (X : StratSSet.{u}) (e : X.obj _⦋1⦌) :
    e ∈ (toMarkedSSet.obj X).marked ↔ X.IsMarked e := Iff.rfl

/-- `1`-trivial embedding `fromMarkedSSet : TauCeti.MarkedSSet ⥤ StratSSet` (`E`) marking
`Y.marked` in degree `1` and all simplices in degrees `m ≥ 2`. -/
@[expose, simps obj] def fromMarkedSSet : TauCeti.MarkedSSet.{u} ⥤ StratSSet.{u} where
  obj Y := ⟨Y.toSSet, markedStrat Y.marked Y.σ_mem_marked⟩
  map {Y _} g := Hom.mk g.hom fun m {x} hx ↦ by
    rcases m with _ | _ | _
    · exact absurd hx ((markedStrat Y.marked Y.σ_mem_marked).not_mem_zero x)
    · exact g.map_mem_marked hx
    · exact Set.mem_univ _

/-- Definitional unfolding of `fromMarkedSSet.obj Y`. -/
lemma fromMarkedSSet_obj_def (Y : TauCeti.MarkedSSet.{u}) :
    fromMarkedSSet.obj Y = ⟨Y.toSSet, markedStrat Y.marked Y.σ_mem_marked⟩ := rfl

/-- The underlying simplicial map of `fromMarkedSSet.map g` is `g.hom`. -/
@[simp, grind =] lemma fromMarkedSSet_map_map {Y Y' : TauCeti.MarkedSSet.{u}} (g : Y ⟶ Y') :
    (fromMarkedSSet.map g).map = g.hom := rfl

/-- A `1`-simplex of `Y.toSSet` is marked in `fromMarkedSSet.obj Y` iff it lies in `Y.marked`. -/
@[simp, grind =] lemma isMarked_fromMarkedSSet_one_iff (Y : TauCeti.MarkedSSet.{u})
    (e : Y.toSSet _⦋1⦌) : (fromMarkedSSet.obj Y).IsMarked e ↔ e ∈ Y.marked := Iff.rfl

/-- Every edge-marked simplicial set embeds as a `1`-trivial stratified simplicial set. -/
lemma isOneTrivial_fromMarkedSSet_obj (Y : TauCeti.MarkedSSet.{u}) :
    IsKTrivial 1 (fromMarkedSSet.obj Y) := by
  rintro (_ | _ | _) hm _ <;> first | lia | exact Set.mem_univ _

/-- Hom-set equivalence `(toMarkedSSet.obj X ⟶ Y) ≃ (X ⟶ fromMarkedSSet.obj Y)`. -/
@[expose]
def toFromMarkedHomEquiv (X : StratSSet.{u}) (Y : TauCeti.MarkedSSet.{u}) :
    (toMarkedSSet.obj X ⟶ Y) ≃ (X ⟶ fromMarkedSSet.obj Y) where
  toFun f := Hom.mk f.hom fun m {x} hx ↦ by
    rcases m with _ | _ | _
    · exact absurd hx (X.not_isMarked_zero x)
    · exact f.map_mem_marked hx
    · exact Set.mem_univ _
  invFun g := ⟨g.map, fun _ he ↦ g.map_marked he⟩
  left_inv _ := TauCeti.MarkedSSet.hom_ext rfl
  right_inv _ := hom_ext rfl

/-- The underlying simplicial map of `toFromMarkedHomEquiv X Y f` is `f.hom`. -/
@[simp, grind =] lemma toFromMarkedHomEquiv_apply_map {X : StratSSet.{u}}
    {Y : TauCeti.MarkedSSet.{u}} (f : toMarkedSSet.obj X ⟶ Y) :
    (toFromMarkedHomEquiv X Y f).map = f.hom := rfl

/-- The underlying simplicial map of `(toFromMarkedHomEquiv X Y).symm g` is `g.map`. -/
@[simp, grind =] lemma toFromMarkedHomEquiv_symm_hom {X : StratSSet.{u}}
    {Y : TauCeti.MarkedSSet.{u}} (g : X ⟶ fromMarkedSSet.obj Y) :
    ((toFromMarkedHomEquiv X Y).symm g).hom = g.map := rfl

/-- `toMarkedSSet` is left adjoint to `fromMarkedSSet` (`M ⊣ E`). -/
@[expose]
def toFromMarkedAdj : toMarkedSSet.{u} ⊣ fromMarkedSSet.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := toFromMarkedHomEquiv
    homEquiv_naturality_left_symm := fun _ _ ↦ TauCeti.MarkedSSet.hom_ext rfl
    homEquiv_naturality_right := fun _ _ ↦ hom_ext rfl }

/-- The hom-set equivalence of `toFromMarkedAdj` at `(X, Y)` is `toFromMarkedHomEquiv X Y`. -/
@[simp] lemma toFromMarkedAdj_homEquiv (X : StratSSet.{u}) (Y : TauCeti.MarkedSSet.{u}) :
    toFromMarkedAdj.homEquiv X Y = toFromMarkedHomEquiv X Y := rfl

/-- The `1`-trivial embedding `fromMarkedSSet` is fully faithful. -/
@[expose]
def fullyFaithfulFromMarkedSSet : fromMarkedSSet.{u}.FullyFaithful where
  preimage f := ⟨f.map, fun _ he ↦ f.map_marked ((isMarked_fromMarkedSSet_one_iff _ _).mpr he)⟩
  map_preimage _ := hom_ext rfl
  preimage_map _ := TauCeti.MarkedSSet.hom_ext rfl

/-- The functor `fromMarkedSSet` is full. -/
instance full_fromMarkedSSet : fromMarkedSSet.{u}.Full := fullyFaithfulFromMarkedSSet.full

/-- The functor `fromMarkedSSet` is faithful. -/
instance faithful_fromMarkedSSet : fromMarkedSSet.{u}.Faithful :=
  fullyFaithfulFromMarkedSSet.faithful

/-- Objectwise section identity `toMarkedSSet.obj (fromMarkedSSet.obj Y) = Y`. -/
lemma toMarkedSSet_obj_fromMarkedSSet_obj (Y : TauCeti.MarkedSSet.{u}) :
    toMarkedSSet.obj (fromMarkedSSet.obj Y) = Y := rfl

/-- Strict section identity `fromMarkedSSet ⋙ toMarkedSSet = 𝟭 TauCeti.MarkedSSet`. -/
lemma fromToMarkedSSet_eq_id :
    fromMarkedSSet.{u} ⋙ toMarkedSSet.{u} = 𝟭 TauCeti.MarkedSSet.{u} := rfl

/-- Natural isomorphism `fromMarkedSSet ⋙ toMarkedSSet ≅ 𝟭 TauCeti.MarkedSSet`. -/
def fromMarkedCompToMarkedIso :
    fromMarkedSSet.{u} ⋙ toMarkedSSet.{u} ≅ 𝟭 TauCeti.MarkedSSet.{u} := Iso.refl _

/-- Objectwise monad identity `fromMarkedSSet.obj (toMarkedSSet.obj X) = (coskFunctor 1).obj X`. -/
lemma fromMarkedSSet_obj_toMarkedSSet_obj (X : StratSSet.{u}) :
    fromMarkedSSet.obj (toMarkedSSet.obj X) = (coskFunctor 1).obj X := by
  rw [fromMarkedSSet_obj_def, toMarkedSSet_obj_def, coskFunctor_def]; congr 1; ext m x
  rw [mem_coskStrat_iff]
  rcases m with _ | _ | m
  · simp
  · simp
  · simp [show ¬ (m + 2 ≤ 1) by lia]

/-- Functorial monad identity `toMarkedSSet ⋙ fromMarkedSSet = coskFunctor 1`. -/
lemma toMarkedCompFromMarked_eq_coskFunctor_one :
    toMarkedSSet.{u} ⋙ fromMarkedSSet.{u} = coskFunctor.{u} 1 :=
  stratSSet_functor_ext (fun X ↦ X.obj) (fun _ ↦ rfl) (fun _ ↦ rfl)
    fromMarkedSSet_obj_toMarkedSSet_obj (fun _ ↦ rfl)

/-- `X` is `1`-trivial iff `fromMarkedSSet.obj (toMarkedSSet.obj X) = X`. -/
lemma isOneTrivial_iff_fromMarkedSSet_toMarkedSSet_eq (X : StratSSet.{u}) :
    IsKTrivial 1 X ↔ fromMarkedSSet.obj (toMarkedSSet.obj X) = X := by
  rw [fromMarkedSSet_obj_toMarkedSSet_obj, isKTrivial_iff_eq_coskFunctor 1 X, eq_comm]

/-- `X` is `1`-trivial iff it lies in the strict image of `fromMarkedSSet`. -/
lemma isOneTrivial_iff_eq_fromMarkedSSet (X : StratSSet.{u}) :
    IsKTrivial 1 X ↔ ∃ Y : TauCeti.MarkedSSet.{u}, X = fromMarkedSSet.obj Y :=
  ⟨fun h ↦ ⟨toMarkedSSet.obj X, ((isOneTrivial_iff_fromMarkedSSet_toMarkedSSet_eq X).mp h).symm⟩,
   by rintro ⟨Y, rfl⟩; exact isOneTrivial_fromMarkedSSet_obj Y⟩

/-- The essential image of `fromMarkedSSet` consists precisely of `1`-trivial objects. -/
@[simp] lemma essImage_fromMarkedSSet_iff (X : StratSSet.{u}) :
    fromMarkedSSet.essImage X ↔ IsKTrivial 1 X :=
  ⟨fun ⟨Y, ⟨e⟩⟩ ↦ (isOneTrivial_fromMarkedSSet_obj Y).of_iso e,
   fun h ↦ ⟨toMarkedSSet.obj X,
     ⟨eqToIso ((isOneTrivial_iff_fromMarkedSSet_toMarkedSSet_eq X).mp h)⟩⟩⟩

/-- Compatibility of `toMarkedSSet` with minimal markings: `M(K^♭) = K^♭`. -/
lemma toMarkedSSet_flat_obj (K : SSet.{u}) :
    toMarkedSSet.obj (flat.obj K) = TauCeti.MarkedSSet.flat.obj K :=
  markedSSet_mk_eq (Set.ext fun e ↦ mem_degenerate_one_iff e)

/-- Compatibility of `toMarkedSSet` with maximal markings: `M(K^♯) = K^♯`. -/
lemma toMarkedSSet_sharp_obj (K : SSet.{u}) :
    toMarkedSSet.obj (sharp.obj K) = TauCeti.MarkedSSet.sharp.obj K :=
  markedSSet_mk_eq (Set.ext fun e ↦
    ⟨fun _ ↦ Set.mem_univ e, fun _ ↦ (SSet.Stratification.mem_maximal_iff e).mpr le_rfl⟩)

/-- Compatibility of `fromMarkedSSet` with minimal markings: $E(K^\flat) = \mathrm{env}_1(K)$. -/
lemma fromMarkedSSet_flat_obj (K : SSet.{u}) :
    fromMarkedSSet.obj (TauCeti.MarkedSSet.flat.obj K) = oneTrivialEnvelope K := by
  rw [← toMarkedSSet_flat_obj, fromMarkedSSet_obj_toMarkedSSet_obj,
    oneTrivialEnvelope_eq_coskFunctor_one_flat]

/-- Compatibility of `fromMarkedSSet` with maximal markings: `E(K^♯) = K^♯`. -/
lemma fromMarkedSSet_sharp_obj (K : SSet.{u}) :
    fromMarkedSSet.obj (TauCeti.MarkedSSet.sharp.obj K) = sharp.obj K := by
  rw [← toMarkedSSet_sharp_obj, fromMarkedSSet_obj_toMarkedSSet_obj,
    ← (isKTrivial_iff_eq_coskFunctor 1 _).mp (isKTrivial_sharp 1 K)]

end PaperLib.StratSSet
