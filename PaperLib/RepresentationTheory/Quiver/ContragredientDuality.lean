module

public import PaperLib.RepresentationTheory.Quiver.Quotient
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.Injective.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.Simple

import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Contragredient Duality over `Qᵒᵖ`, Reflexivity, and Dual Annihilator Lattices

This module develops contragredient duality `D_Q : (QuiverRep k Q)ᵒᵖ ⥤ QuiverRep k Qᵒᵖ` for quiver
representations over a field `k`, exactness and mono/epi reversal, double-dual evaluation and
reflexivity, the `k`-linear anti-equivalence on pointwise finite-dimensional representations,
vertex simple and projective–injective duality, and the dual-annihilator Galois anti-isomorphism.

## Main declarations

* `TauCeti.QuiverRep.dualRep`, `TauCeti.QuiverRep.dualMap`, `TauCeti.QuiverRep.dualMapIso`,
  `TauCeti.QuiverRep.dualFunctor`: contragredient dual representations, morphisms, and functor.
* `TauCeti.QuiverRep.epi_dualMap_iff_mono`, `TauCeti.QuiverRep.mono_dualMap_iff_epi`,
  `TauCeti.QuiverRep.shortExact_dualMap_iff`: mono/epi and short-exact duality.
* `TauCeti.QuiverRep.pullOpOp`, `TauCeti.QuiverRep.dualDoubleRep`,
  `TauCeti.QuiverRep.doubleDualHom`, `TauCeti.QuiverRep.isIso_doubleDualHom_iff`,
  `TauCeti.QuiverRep.finDimDualEquivalence`: reflexivity and `k`-linear anti-equivalence.
* `TauCeti.QuiverRep.dualSimpleRepIso`, `TauCeti.QuiverRep.dualIndecProjRepIso`,
  `TauCeti.QuiverRep.indecProjRepIsoDualIndecInjRep`: simple and projective–injective duality.
* `TauCeti.QuiverSubrep.dualAnnihilator`, `TauCeti.QuiverSubrep.dualAnnihilatorOrderIso`,
  `TauCeti.QuiverSubrep.dualQuotientRepIso`, `TauCeti.QuiverSubrep.dualSubrepIsoQuotient` (with
  commuting triangles `dualQuotientRepIso_hom_comp_ι`, `mkQ_comp_dualSubrepIsoQuotient_inv`):
  dual-annihilator lattice anti-isomorphism and subobject–quotient duality.
-/

public section

namespace TauCeti
open CategoryTheory CategoryTheory.Limits Opposite
/-! ### 1. Contragredient Dual Functor, Exactness, Double Evaluation, and Reflexivity -/
namespace QuiverRep
section GeneralDuality
universe u v w
variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
/-- Prefunctor placing `Module.Dual k (M.obj (unop v))` at `v : Qᵒᵖ` and transposed arrow maps. -/
@[expose] def dualPrefunctor (M : QuiverRep.{u, v, w, u} k Q) : Qᵒᵖ ⥤q ModuleCat.{u, u} k where
  obj v := ModuleCat.of k (Module.Dual k (M.obj (unop v)))
  map {_ _} e := ModuleCat.ofHom (Module.Dual.transpose (M.map e.unop.toPath).hom)

/-- Contragredient dual representation `D_Q(M)` over `Qᵒᵖ`. -/
@[expose] def dualRep (M : QuiverRep.{u, v, w, u} k Q) : QuiverRep.{u, v, w, u} k Qᵒᵖ :=
  Paths.lift (dualPrefunctor M)

/-- Definitional unfolding of `dualRep M`. -/
theorem dualRep_def (M : QuiverRep.{u, v, w, u} k Q) : dualRep M = Paths.lift (dualPrefunctor M) :=
  (rfl)

/-- Vertex space of `dualRep M` at `v : Qᵒᵖ` is `Module.Dual k (M.obj (unop v))`. -/
@[simp, grind =] theorem dualRep_obj (M : QuiverRep.{u, v, w, u} k Q) (v : Qᵒᵖ) :
    (dualRep M).obj ((Paths.of Qᵒᵖ).obj v) = ModuleCat.of k (Module.Dual k (M.obj (unop v))) := rfl

private theorem dualRep_map_toPath (M : QuiverRep.{u, v, w, u} k Q) {v₁ v₂ : Qᵒᵖ} (e : v₁ ⟶ v₂) :
    (dualRep M).map e.toPath = ModuleCat.ofHom (Module.Dual.transpose (M.map e.unop.toPath).hom) :=
  Paths.lift_toPath (dualPrefunctor M) e

/-- Evaluation of the arrow action of `dualRep M` along `e : v₁ ⟶ v₂` in `Qᵒᵖ`. -/
@[simp, grind =] theorem dualRep_map_toPath_apply (M : QuiverRep.{u, v, w, u} k Q) {v₁ v₂ : Qᵒᵖ}
    (e : v₁ ⟶ v₂) (φ : Module.Dual k (M.obj (unop v₁))) (x : M.obj (unop v₂)) :
    LinearMap.toAddHom (((dualRep M).map e.toPath).hom φ) x = φ ((M.map e.unop.toPath).hom x) :=
  congrArg (fun g : (dualRep M).obj ((Paths.of Qᵒᵖ).obj v₁) ⟶
    (dualRep M).obj ((Paths.of Qᵒᵖ).obj v₂) ↦ LinearMap.toAddHom (g.hom φ) x)
      (dualRep_map_toPath M e)

/-- Contragredient dual morphism `D_Q(f) : dualRep N ⟶ dualRep M` via `Module.Dual.transpose`. -/
def dualMap {M N : QuiverRep.{u, v, w, u} k Q} (f : M ⟶ N) : dualRep N ⟶ dualRep M :=
  let app : ∀ v : Qᵒᵖ, (dualRep N).obj v ⟶ (dualRep M).obj v :=
    fun v ↦ ModuleCat.ofHom (Module.Dual.transpose (f.app (unop v)).hom)
  { app := app
    naturality := fun {v₁ v₂} p ↦ Paths.induction_fixed_source
      (P := fun {v₂} p ↦ (dualRep N).map p ≫ app v₂ = app v₁ ≫ (dualRep M).map p) (by simp)
      (fun {u₁ u₂} q e ih ↦ by
        have he : (dualRep N).map ((Paths.of Qᵒᵖ).map e) ≫ app u₂ =
            app u₁ ≫ (dualRep M).map ((Paths.of Qᵒᵖ).map e) := by
          erw [dualRep_map_toPath N e, dualRep_map_toPath M e]
          refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_)
          let φ' : Module.Dual k (N.obj (unop u₁)) := φ
          exact congrArg φ'
            (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality e.unop.toPath)) x).symm
        simp only [Functor.map_comp, Category.assoc]; erw [he, ← Category.assoc, ih, Category.assoc]
      ) p }

/-- Definitional unfolding of `(dualMap f).app`. -/
theorem dualMap_def {M N : QuiverRep.{u, v, w, u} k Q} (f : M ⟶ N) : (dualMap f).app =
    fun v : Paths Qᵒᵖ ↦ ModuleCat.ofHom (Module.Dual.transpose (f.app (unop v)).hom) := (rfl)

/-- Component of `dualMap f` at vertex `v : Qᵒᵖ`. -/
@[simp, grind =] theorem dualMap_app {M N : QuiverRep.{u, v, w, u} k Q} (f : M ⟶ N) (v : Qᵒᵖ) :
    (dualMap f).app ((Paths.of Qᵒᵖ).obj v) =
      ModuleCat.ofHom (Module.Dual.transpose (f.app (unop v)).hom) := (rfl)

/-- `dualMap` preserves identity morphisms. -/
@[simp, grind =] theorem dualMap_id (M : QuiverRep.{u, v, w, u} k Q) :
    dualMap (𝟙 M) = 𝟙 (dualRep M) := NatTrans.ext (funext fun (_ : Qᵒᵖ) ↦ ModuleCat.hom_ext
  (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl))

/-- `dualMap` reverses composition of morphisms. -/
@[simp, grind =] theorem dualMap_comp {L M N : QuiverRep.{u, v, w, u} k Q} (f : L ⟶ M)
    (g : M ⟶ N) : dualMap (f ≫ g) = dualMap g ≫ dualMap f := NatTrans.ext (funext fun (_ : Qᵒᵖ) ↦
  ModuleCat.hom_ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl))

/-- `dualMap` preserves zero morphisms. -/
@[simp, grind =] theorem dualMap_zero (M N : QuiverRep.{u, v, w, u} k Q) :
    dualMap (0 : M ⟶ N) = 0 :=
  NatTrans.ext (funext fun (v : Qᵒᵖ) ↦ ModuleCat.hom_ext
    (LinearMap.ext fun (φ : Module.Dual k (N.obj (unop v))) ↦ LinearMap.ext fun x ↦ by
      have h0 : (0 : M ⟶ N).app (unop v) = 0 := rfl
      change φ (((0 : M ⟶ N).app (unop v)).hom x) = 0; rw [h0]; exact map_zero φ))

/-- `dualMap` preserves addition of morphisms. -/
@[simp, grind =] theorem dualMap_add {M N : QuiverRep.{u, v, w, u} k Q} (f g : M ⟶ N) :
    dualMap (f + g) = dualMap f + dualMap g :=
  NatTrans.ext (funext fun (v : Qᵒᵖ) ↦ ModuleCat.hom_ext
    (LinearMap.ext fun (φ : Module.Dual k (N.obj (unop v))) ↦ LinearMap.ext fun x ↦
      map_add φ ((f.app (unop v)).hom x) ((g.app (unop v)).hom x)))

/-- `dualMap` preserves scalar multiplication of morphisms. -/
@[simp, grind =] theorem dualMap_smul {M N : QuiverRep.{u, v, w, u} k Q} (c : k) (f : M ⟶ N) :
    dualMap (c • f) = c • dualMap f :=
  NatTrans.ext (funext fun (v : Qᵒᵖ) ↦ ModuleCat.hom_ext
    (LinearMap.ext fun (φ : Module.Dual k (N.obj (unop v))) ↦ LinearMap.ext fun x ↦
      map_smul φ c ((f.app (unop v)).hom x)))

/-- Contragredient duality carries an isomorphism `M ≅ N` to `dualRep N ≅ dualRep M`. -/
def dualMapIso {M N : QuiverRep.{u, v, w, u} k Q} (e : M ≅ N) : dualRep N ≅ dualRep M :=
  { hom := dualMap e.hom, inv := dualMap e.inv
    hom_inv_id := by rw [← dualMap_comp, e.inv_hom_id, dualMap_id]
    inv_hom_id := by rw [← dualMap_comp, e.hom_inv_id, dualMap_id] }

/-- Forward morphism of `dualMapIso e` is `dualMap e.hom`. -/
@[simp, grind =] theorem dualMapIso_hom {M N : QuiverRep.{u, v, w, u} k Q} (e : M ≅ N) :
    (dualMapIso e).hom = dualMap e.hom := (rfl)

/-- Inverse morphism of `dualMapIso e` is `dualMap e.inv`. -/
@[simp, grind =] theorem dualMapIso_inv {M N : QuiverRep.{u, v, w, u} k Q} (e : M ≅ N) :
    (dualMapIso e).inv = dualMap e.inv := (rfl)

variable (k Q) in
/-- Contragredient duality bundled as a `k`-linear functor `(QuiverRep k Q)ᵒᵖ ⥤ QuiverRep k Qᵒᵖ`. -/
@[expose] def dualFunctor : (QuiverRep.{u, v, w, u} k Q)ᵒᵖ ⥤ QuiverRep.{u, v, w, u} k Qᵒᵖ :=
  { obj M := dualRep (unop M), map f := dualMap f.unop
    map_id M := dualMap_id (unop M), map_comp f g := dualMap_comp g.unop f.unop }

/-- Object action of `dualFunctor k Q`. -/
@[simp, grind =] theorem dualFunctor_obj (M : (QuiverRep.{u, v, w, u} k Q)ᵒᵖ) :
    (dualFunctor k Q).obj M = dualRep (unop M) := rfl

/-- Morphism action of `dualFunctor k Q`. -/
@[simp, grind =] theorem dualFunctor_map {M N : (QuiverRep.{u, v, w, u} k Q)ᵒᵖ} (f : M ⟶ N) :
    (dualFunctor k Q).map f = dualMap f.unop := rfl

/-- `dualFunctor k Q` is additive. -/
instance instAdditiveDualFunctor : (dualFunctor k Q).Additive where
  map_add {_ _} f g := dualMap_add f.unop g.unop

/-- `dualFunctor k Q` is `k`-linear. -/
instance instLinearDualFunctor : (dualFunctor k Q).Linear k where
  map_smul {_ _} f c := dualMap_smul c f.unop

/-- Over a field `k`, `dualFunctor k Q` is faithful. -/
instance instFaithfulDualFunctor : (dualFunctor k Q).Faithful where
  map_injective {M _} _ _ hfg := Quiver.Hom.unop_inj <| NatTrans.ext <| funext fun (a : Q) ↦
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      @Module.eval_apply_injective k ((unop M).obj ((Paths.of Q).obj a)) _ _ _ _ _ _
        (LinearMap.ext fun φ ↦ LinearMap.congr_fun (LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom (congr_app hfg ((Paths.of Qᵒᵖ).obj (op a)))) φ) x)

/-- `dualMap f` is an epimorphism if and only if `f` is a monomorphism. -/
@[grind =] theorem epi_dualMap_iff_mono {M N : QuiverRep.{u, v, w, u} k Q} (f : M ⟶ N) :
    Epi (dualMap f) ↔ Mono f :=
  ⟨fun _ ↦ @NatTrans.mono_of_mono_app _ _ _ _ _ _ f fun a ↦ by
      change Q at a; have hv : Epi ((dualMap f).app ((Paths.of Qᵒᵖ).obj (op a))) := inferInstance
      exact (ModuleCat.mono_iff_injective _).mpr
        (LinearMap.dualMap_surjective_iff.mp ((ModuleCat.epi_iff_surjective _).mp hv)),
    fun _ ↦ @NatTrans.epi_of_epi_app _ _ _ _ _ _ (dualMap f) fun v ↦ by
      change Qᵒᵖ at v; have ha : Mono (f.app ((Paths.of Q).obj (unop v))) := inferInstance
      exact (ModuleCat.epi_iff_surjective _).mpr
        (LinearMap.dualMap_surjective_iff.mpr ((ModuleCat.mono_iff_injective _).mp ha))⟩

/-- `dualMap f` is a monomorphism if and only if `f` is an epimorphism. -/
@[grind =] theorem mono_dualMap_iff_epi {M N : QuiverRep.{u, v, w, u} k Q} (f : M ⟶ N) :
    Mono (dualMap f) ↔ Epi f :=
  ⟨fun _ ↦ @NatTrans.epi_of_epi_app _ _ _ _ _ _ f fun a ↦ by
      change Q at a; have hv : Mono ((dualMap f).app ((Paths.of Qᵒᵖ).obj (op a))) := inferInstance
      exact (ModuleCat.epi_iff_surjective _).mpr
        (LinearMap.dualMap_injective_iff.mp ((ModuleCat.mono_iff_injective _).mp hv)),
    fun _ ↦ @NatTrans.mono_of_mono_app _ _ _ _ _ _ (dualMap f) fun v ↦ by
      change Qᵒᵖ at v; have ha : Epi (f.app ((Paths.of Q).obj (unop v))) := inferInstance
      exact (ModuleCat.mono_iff_injective _).mpr
        (LinearMap.dualMap_injective_iff.mpr ((ModuleCat.epi_iff_surjective _).mp ha))⟩

/-- Contragredient duality reverses and reflects short exact sequences of quiver representations. -/
theorem shortExact_dualMap_iff {L M N : QuiverRep.{u, v, w, u} k Q}
    (f : L ⟶ M) (g : M ⟶ N) (hfg : f ≫ g = 0) :
    (ShortComplex.mk (dualMap g) (dualMap f)
        (by rw [← dualMap_comp, hfg, dualMap_zero])).ShortExact ↔
      (ShortComplex.mk f g hfg).ShortExact := by
  refine ⟨fun hse ↦ ?_, fun hse ↦ ?_⟩
  · have : Mono f := (epi_dualMap_iff_mono f).mp hse.epi_g
    have : Epi g := (mono_dualMap_iff_epi g).mp hse.mono_f
    refine ShortComplex.shortExact_of_forall_evaluation _ fun a ↦ ShortComplex.ShortExact.mk'
      (by rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]; change Q at a
          have hv := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
            (hse.exact.map ((evaluation (Paths Qᵒᵖ) (ModuleCat k)).obj ((Paths.of Qᵒᵖ).obj (op a))))
          refine (Subspace.dualAnnihilator_inj.mp ?_).symm
          rwa [← LinearMap.range_dualMap_eq_dualAnnihilator_ker,
            ← LinearMap.ker_dualMap_eq_dualAnnihilator_range])
      (inferInstanceAs (Mono (f.app a))) (inferInstanceAs (Epi (g.app a)))
  · have : Mono (dualMap g) := (mono_dualMap_iff_epi g).mpr hse.epi_g
    have : Epi (dualMap f) := (epi_dualMap_iff_mono f).mpr hse.mono_f
    refine ShortComplex.shortExact_of_forall_evaluation _ fun v ↦ ShortComplex.ShortExact.mk'
      (by rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]; change Qᵒᵖ at v
          have ha : LinearMap.range (f.app ((Paths.of Q).obj (unop v))).hom =
              LinearMap.ker (g.app ((Paths.of Q).obj (unop v))).hom :=
            (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (hse.exact.map
              ((evaluation (Paths Q) (ModuleCat k)).obj ((Paths.of Q).obj (unop v))))
          change LinearMap.range (LinearMap.dualMap (g.app ((Paths.of Q).obj (unop v))).hom) =
            LinearMap.ker (LinearMap.dualMap (f.app ((Paths.of Q).obj (unop v))).hom)
          rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
            LinearMap.ker_dualMap_eq_dualAnnihilator_range, ha])
      (inferInstanceAs (Mono ((dualMap g).app v))) (inferInstanceAs (Epi ((dualMap f).app v)))

/-- Prefunctor pulling back a representation over `Qᵒᵖᵒᵖ` to `Q` along `a ↦ op (op a)`. -/
@[expose] def pullOpOpPrefunctor (L : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ) :
    Q ⥤q ModuleCat.{u, u} k where
  obj a := L.obj (op (op a))
  map {_ _} e := L.map ((Paths.of Qᵒᵖᵒᵖ).map (Quiver.Hom.op (Quiver.Hom.op e)))

/-- Pullback of a representation over `Qᵒᵖᵒᵖ` to `Q` along `a ↦ op (op a)`, `e ↦ e.op.op`. -/
@[expose] def pullOpOp (L : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ) : QuiverRep.{u, v, w, u} k Q :=
  Paths.lift (pullOpOpPrefunctor L)

/-- Definitional unfolding of `pullOpOp L`. -/
theorem pullOpOp_def (L : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ) :
    pullOpOp L = Paths.lift (pullOpOpPrefunctor L) := (rfl)

/-- Vertex space of `pullOpOp L` at vertex `a : Q`. -/
@[simp, grind =] theorem pullOpOp_obj (L : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ) (a : Q) :
    (pullOpOp L).obj ((Paths.of Q).obj a) = L.obj ((Paths.of Qᵒᵖᵒᵖ).obj (op (op a))) := rfl

/-- Action of `pullOpOp L` on a single arrow `e : a ⟶ b` of `Q`. -/
@[simp] theorem pullOpOp_map_toPath (L : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ) {a b : Q} (e : a ⟶ b) :
    (pullOpOp L).map e.toPath =
      L.map ((Paths.of Qᵒᵖᵒᵖ).map (Quiver.Hom.op (Quiver.Hom.op e))) :=
  Paths.lift_toPath (pullOpOpPrefunctor L) e

/-- Pullback of a morphism over `Qᵒᵖᵒᵖ` to `Q`. -/
def pullOpOpMap {L₁ L₂ : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ} (f : L₁ ⟶ L₂) :
    pullOpOp L₁ ⟶ pullOpOp L₂ :=
  let app : ∀ a : Q, (pullOpOp L₁).obj a ⟶ (pullOpOp L₂).obj a :=
    fun a ↦ f.app ((Paths.of Qᵒᵖᵒᵖ).obj (op (op a)))
  { app := app
    naturality := fun {a b} p ↦ Paths.induction_fixed_source
      (P := fun {b} p ↦ (pullOpOp L₁).map p ≫ app b = app a ≫ (pullOpOp L₂).map p) (by simp)
      (fun {c d} q e ih ↦ by
        have he : (pullOpOp L₁).map ((Paths.of Q).map e) ≫ app d =
            app c ≫ (pullOpOp L₂).map ((Paths.of Q).map e) := by
          erw [pullOpOp_map_toPath L₁ e, pullOpOp_map_toPath L₂ e]
          exact f.naturality ((Paths.of Qᵒᵖᵒᵖ).map (Quiver.Hom.op (Quiver.Hom.op e)))
        simp only [Functor.map_comp, Category.assoc]; erw [he, ← Category.assoc, ih, Category.assoc]
      ) p }

/-- Definitional unfolding of `(pullOpOpMap f).app`. -/
theorem pullOpOpMap_def {L₁ L₂ : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ} (f : L₁ ⟶ L₂) :
    (pullOpOpMap f).app = fun a : Paths Q ↦ f.app ((Paths.of Qᵒᵖᵒᵖ).obj (op (op a))) := (rfl)

/-- Component of `pullOpOpMap f` at vertex `a : Q`. -/
@[simp, grind =] theorem pullOpOpMap_app {L₁ L₂ : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ}
    (f : L₁ ⟶ L₂) (a : Q) :
    (pullOpOpMap f).app ((Paths.of Q).obj a) = f.app ((Paths.of Qᵒᵖᵒᵖ).obj (op (op a))) := (rfl)

/-- `pullOpOpMap` preserves identity morphisms. -/
@[simp, grind =] theorem pullOpOpMap_id (L : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ) :
    pullOpOpMap (𝟙 L) = 𝟙 (pullOpOp L) := NatTrans.ext (funext fun _ ↦ rfl)

/-- `pullOpOpMap` preserves composition of morphisms. -/
@[simp, grind =] theorem pullOpOpMap_comp {L₁ L₂ L₃ : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ}
    (f : L₁ ⟶ L₂) (g : L₂ ⟶ L₃) :
    pullOpOpMap (f ≫ g) = pullOpOpMap f ≫ pullOpOpMap g := NatTrans.ext (funext fun _ ↦ rfl)

/-- Pullback of an isomorphism over `Qᵒᵖᵒᵖ` to `Q`. -/
def pullOpOpIso {L₁ L₂ : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ} (e : L₁ ≅ L₂) :
    pullOpOp L₁ ≅ pullOpOp L₂ :=
  { hom := pullOpOpMap e.hom, inv := pullOpOpMap e.inv
    hom_inv_id := by rw [← pullOpOpMap_comp, e.hom_inv_id, pullOpOpMap_id]
    inv_hom_id := by rw [← pullOpOpMap_comp, e.inv_hom_id, pullOpOpMap_id] }

/-- Forward morphism of `pullOpOpIso e` is `pullOpOpMap e.hom`. -/
@[simp, grind =] theorem pullOpOpIso_hom {L₁ L₂ : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ} (e : L₁ ≅ L₂) :
    (pullOpOpIso e).hom = pullOpOpMap e.hom := (rfl)

/-- Inverse morphism of `pullOpOpIso e` is `pullOpOpMap e.inv`. -/
@[simp, grind =] theorem pullOpOpIso_inv {L₁ L₂ : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ} (e : L₁ ≅ L₂) :
    (pullOpOpIso e).inv = pullOpOpMap e.inv := (rfl)

/-- The double contragredient dual `D_{Qᵒᵖ}(D_Q(M))` viewed as a representation of `Q`. -/
@[expose] def dualDoubleRep (M : QuiverRep.{u, v, w, u} k Q) : QuiverRep.{u, v, w, u} k Q :=
  pullOpOp (dualRep (dualRep M))

/-- Definitional unfolding of `dualDoubleRep M`. -/
theorem dualDoubleRep_def (M : QuiverRep.{u, v, w, u} k Q) :
    dualDoubleRep M = pullOpOp (dualRep (dualRep M)) := (rfl)

/-- Vertex space of `dualDoubleRep M` at vertex `a : Q`. -/
@[simp, grind =] theorem dualDoubleRep_obj (M : QuiverRep.{u, v, w, u} k Q) (a : Q) :
    (dualDoubleRep M).obj ((Paths.of Q).obj a) =
      ModuleCat.of k (Module.Dual k (Module.Dual k (M.obj a))) := rfl

/-- Canonical double-evaluation morphism `η_M : M ⟶ dualDoubleRep M`. -/
def doubleDualHom (M : QuiverRep.{u, v, w, u} k Q) : M ⟶ dualDoubleRep M :=
  let app : ∀ a : Q, M.obj a ⟶ (dualDoubleRep M).obj a :=
    fun a ↦ ModuleCat.ofHom (Module.Dual.eval k (M.obj a))
  { app := app
    naturality := fun {a b} p ↦ Paths.induction_fixed_source
      (P := fun {b} p ↦ M.map p ≫ app b = app a ≫ (dualDoubleRep M).map p) (by simp)
      (fun {c d} q e ih ↦ by
        have he : M.map ((Paths.of Q).map e) ≫ app d =
            app c ≫ (dualDoubleRep M).map ((Paths.of Q).map e) := by
          erw [pullOpOp_map_toPath (dualRep (dualRep M)) e,
            dualRep_map_toPath (dualRep M) (Quiver.Hom.op (Quiver.Hom.op e)),
            dualRep_map_toPath M (Quiver.Hom.op e)]; rfl
        simp only [Functor.map_comp, Category.assoc]; erw [he, ← Category.assoc, ih, Category.assoc]
      ) p }

/-- Definitional unfolding of `(doubleDualHom M).app`. -/
theorem doubleDualHom_def (M : QuiverRep.{u, v, w, u} k Q) : (doubleDualHom M).app =
    fun a : Paths Q ↦ ModuleCat.ofHom (Module.Dual.eval k (M.obj a)) := (rfl)

/-- Component of `doubleDualHom M` at vertex `a : Q`. -/
@[simp, grind =] theorem doubleDualHom_app (M : QuiverRep.{u, v, w, u} k Q) (a : Q) :
    (doubleDualHom M).app ((Paths.of Q).obj a) =
      ModuleCat.ofHom (Module.Dual.eval k (M.obj a)) := (rfl)

/-- Naturality of `doubleDualHom` with respect to `f : M ⟶ N`. -/
@[reassoc (attr := simp)] theorem doubleDualHom_naturality
    {M N : QuiverRep.{u, v, w, u} k Q} (f : M ⟶ N) :
    f ≫ doubleDualHom N = doubleDualHom M ≫ pullOpOpMap (dualMap (dualMap f)) :=
  NatTrans.ext (funext fun (_ : Q) ↦ ModuleCat.hom_ext
    (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl))

/-- Over a field `k`, `doubleDualHom M : M ⟶ dualDoubleRep M` is always a monomorphism. -/
instance mono_doubleDualHom (M : QuiverRep.{u, v, w, u} k Q) : Mono (doubleDualHom M) :=
  @NatTrans.mono_of_mono_app _ _ _ _ _ _ (doubleDualHom M) fun a ↦ by
    change Q at a; exact (ModuleCat.mono_iff_injective _).mpr (Module.eval_apply_injective k)

/-- **Reflexivity Characterization**: `IsIso (doubleDualHom M) ↔ IsFinDim k Q M`. -/
@[simp, grind =] theorem isIso_doubleDualHom_iff (M : QuiverRep.{u, v, w, u} k Q) :
    IsIso (doubleDualHom M) ↔ IsFinDim k Q M := by
  rw [NatTrans.isIso_iff_isIso_app, isFinDim_iff]
  refine forall_congr' fun a ↦ ?_; change Q at a; rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (Module.Dual.eval k (M.obj a)) ↔ FiniteDimensional k (M.obj a)
  exact ⟨fun h ↦ @Module.instFiniteDimensionalOfIsReflexive k (M.obj a) _ _ _ ⟨h⟩,
    fun _ ↦ (Module.IsReflexive.of_finite_of_free k (M.obj a)).bijective_dual_eval'⟩

/-- Pointwise finite-dimensionality is preserved by contragredient duality. -/
theorem isFinDim_dualRep {M : QuiverRep.{u, v, w, u} k Q} (hM : IsFinDim k Q M) :
    IsFinDim k Qᵒᵖ (dualRep M) := by
  rw [isFinDim_iff] at hM ⊢; intro (v : Qᵒᵖ)
  have : FiniteDimensional k (M.obj ((Paths.of Q).obj (unop v))) := hM ((Paths.of Q).obj (unop v))
  exact inferInstanceAs (FiniteDimensional k (Module.Dual k (M.obj ((Paths.of Q).obj (unop v)))))

/-- Pointwise finite-dimensionality is preserved under `pullOpOp`. -/
theorem isFinDim_pullOpOp {L : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ} (hL : IsFinDim k Qᵒᵖᵒᵖ L) :
    IsFinDim k Q (pullOpOp L) := by
  rw [isFinDim_iff] at hL ⊢; exact fun a ↦ hL ((Paths.of Qᵒᵖᵒᵖ).obj (op (op a)))

/-- Contragredient duality preserves vertex dimensions at every finite-dimensional vertex space. -/
theorem dimVector_dualRep (M : QuiverRep.{u, v, w, u} k Q) (v : Q)
    [hv : FiniteDimensional k (M.obj ((Paths.of Q).obj v))] :
    dimVector (dualRep M) (op v) = dimVector M v := by
  let : FiniteDimensional k (vertexSpace k Q M v) := hv; rw [dimVector_apply, dimVector_apply]
  exact (Module.Free.chooseBasis k (vertexSpace k Q M v)).toDualEquiv.symm.finrank_eq

private noncomputable def dualPullOpOpIso (L : QuiverRep.{u, v, w, u} k Qᵒᵖᵒᵖ) :
    dualRep (pullOpOp L) ≅ pullOpOp (dualRep L) :=
  let eqObj : ∀ v : Paths Qᵒᵖ, (dualRep (pullOpOp L)).obj v = (pullOpOp (dualRep L)).obj v :=
    fun _ ↦ rfl
  NatIso.ofComponents (fun v ↦ eqToIso (eqObj v)) fun {v₁ v₂} p ↦
    Paths.induction_fixed_source
      (P := fun {v₂} p ↦ (dualRep (pullOpOp L)).map p ≫ eqToHom (eqObj v₂) =
        eqToHom (eqObj v₁) ≫ (pullOpOp (dualRep L)).map p) (by simp)
      (fun {_ _} q e ih ↦ by
        have he : (dualRep (pullOpOp L)).map ((Paths.of Qᵒᵖ).map e) =
            (pullOpOp (dualRep L)).map ((Paths.of Qᵒᵖ).map e) :=
          ((dualRep_map_toPath (pullOpOp L) e).trans
            (congrArg (fun m ↦ ModuleCat.ofHom (Module.Dual.transpose m.hom))
              (pullOpOp_map_toPath L e.unop))).trans
            ((pullOpOp_map_toPath (dualRep L) e).trans
              (dualRep_map_toPath L (Quiver.Hom.op (Quiver.Hom.op e)))).symm
        have ih' := (Category.comp_id _).symm.trans (ih.trans (Category.id_comp _))
        exact ((Category.comp_id _).trans
          ((dualRep (pullOpOp L)).map_comp q ((Paths.of Qᵒᵖ).map e))).trans
            ((congrArg₂ CategoryStruct.comp ih' he).trans
              (((Category.id_comp _).trans
                ((pullOpOp (dualRep L)).map_comp q ((Paths.of Qᵒᵖ).map e))).symm))) p

variable (k Q) in
/-- Contragredient duality restricted to pointwise finite-dimensional quiver representations. -/
@[expose] def finDimDualFunctor :
    ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, u} k Q) ⥤
      (ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, u} k Qᵒᵖ))ᵒᵖ where
  obj M := op ⟨dualRep M.obj, isFinDim_dualRep M.property⟩
  map f := Quiver.Hom.op (ObjectProperty.homMk (dualMap f.hom))
  map_id M := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (dualMap_id M.obj))
  map_comp f g := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (dualMap_comp f.hom g.hom))

/-- Object action of `finDimDualFunctor k Q`. -/
@[simp, grind =] theorem finDimDualFunctor_obj
    (M : ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, u} k Q)) :
    (finDimDualFunctor k Q).obj M = op ⟨dualRep M.obj, isFinDim_dualRep M.property⟩ := rfl

/-- Morphism action of `finDimDualFunctor k Q`. -/
@[simp, grind =] theorem finDimDualFunctor_map
    {M N : ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, u} k Q)} (f : M ⟶ N) :
    (finDimDualFunctor k Q).map f = Quiver.Hom.op (ObjectProperty.homMk (dualMap f.hom)) := rfl

/-- `finDimDualFunctor k Q` is additive. -/
instance instAdditiveFinDimDualFunctor : (finDimDualFunctor k Q).Additive where
  map_add {_ _} f g := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (dualMap_add f.hom g.hom))

/-- `finDimDualFunctor k Q` is `k`-linear. -/
instance instLinearFinDimDualFunctor : (finDimDualFunctor k Q).Linear k where
  map_smul {_ _} f c := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (dualMap_smul c f.hom))

/-- `finDimDualFunctor k Q` is faithful. -/
instance instFaithfulFinDimDualFunctor : (finDimDualFunctor k Q).Faithful where
  map_injective {_ _} _ _ hfg := ObjectProperty.hom_ext _ <| Quiver.Hom.op_inj <|
    (dualFunctor k Q).map_injective <|
      congrArg (ObjectProperty.ι (IsFinDim k Qᵒᵖ)).map (Quiver.Hom.op_inj hfg)

/-- `finDimDualFunctor k Q` is full. -/
instance instFullFinDimDualFunctor : (finDimDualFunctor k Q).Full where
  map_surjective {M N} g := by
    have : IsIso (doubleDualHom N.obj) := (isIso_doubleDualHom_iff N.obj).mpr N.property
    let eN : N.obj ≅ dualDoubleRep N.obj := asIso (doubleDualHom N.obj)
    let h' : dualDoubleRep M.obj ⟶ dualDoubleRep N.obj := pullOpOpMap (dualMap g.unop.hom)
    let f : M.obj ⟶ N.obj := doubleDualHom M.obj ≫ h' ≫ eN.inv
    refine ⟨ObjectProperty.homMk f, Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ ?_)⟩
    refine NatTrans.ext (funext fun (v : Qᵒᵖ) ↦ ModuleCat.hom_ext
      (LinearMap.ext fun (ψ : Module.Dual k (N.obj.obj (unop v))) ↦ LinearMap.ext fun x ↦ ?_))
    have hf_comp : f ≫ doubleDualHom N.obj = doubleDualHom M.obj ≫ h' :=
      (Category.assoc (doubleDualHom M.obj) (h' ≫ eN.inv) eN.hom).trans
        (congrArg (doubleDualHom M.obj ≫ ·) ((Category.assoc h' eN.inv eN.hom).trans
          ((congrArg (h' ≫ ·) eN.inv_hom_id).trans (Category.comp_id h'))))
    exact LinearMap.congr_fun (LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (congr_app hf_comp ((Paths.of Q).obj (unop v)))) x) ψ

/-- `finDimDualFunctor k Q` is essentially surjective. -/
instance instEssSurjFinDimDualFunctor : (finDimDualFunctor k Q).EssSurj where
  mem_essImage Y := by
    let N := unop Y; let M0 : QuiverRep.{u, v, w, u} k Q := pullOpOp (dualRep N.obj)
    have hM0 : IsFinDim k Q M0 := isFinDim_pullOpOp (isFinDim_dualRep N.property)
    have : IsIso (doubleDualHom N.obj) := (isIso_doubleDualHom_iff N.obj).mpr N.property
    let e0 := dualPullOpOpIso (dualRep N.obj) ≪≫ (asIso (doubleDualHom N.obj)).symm
    exact ⟨⟨M0, hM0⟩, ⟨Iso.op (ObjectProperty.isoMk (IsFinDim k Qᵒᵖ)
      (X := N) (Y := ⟨dualRep M0, isFinDim_dualRep hM0⟩) e0.symm)⟩⟩

/-- `finDimDualFunctor k Q` is an equivalence of categories. -/
instance instIsEquivalenceFinDimDualFunctor : (finDimDualFunctor k Q).IsEquivalence := {}

variable (k Q) in
/-- **Contragredient Anti-Equivalence**: `k`-linear categorical equivalence between
`FullSubcategory (IsFinDim k Q)` and `(FullSubcategory (IsFinDim k Qᵒᵖ))ᵒᵖ`. -/
noncomputable def finDimDualEquivalence :
    ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, u} k Q) ≌
      (ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, u} k Qᵒᵖ))ᵒᵖ :=
  (finDimDualFunctor k Q).asEquivalence

/-- The forward functor of `finDimDualEquivalence k Q` is `finDimDualFunctor k Q`. -/
@[simp, grind =] theorem finDimDualEquivalence_functor :
    (finDimDualEquivalence.{u, v, w} k Q).functor = finDimDualFunctor k Q := (rfl)

/-- `(finDimDualEquivalence k Q).functor` is additive. -/
instance instAdditiveFinDimDualEquivalenceFunctor :
    (finDimDualEquivalence k Q).functor.Additive := inferInstanceAs (finDimDualFunctor k Q).Additive

/-- `(finDimDualEquivalence k Q).functor` is `k`-linear. -/
instance instLinearFinDimDualEquivalenceFunctor :
    (finDimDualEquivalence k Q).functor.Linear k :=
  inferInstanceAs ((finDimDualFunctor k Q).Linear k)

/-- `(finDimDualEquivalence k Q).inverse` is additive. -/
instance instAdditiveFinDimDualEquivalenceInverse :
    (finDimDualEquivalence k Q).inverse.Additive := (finDimDualEquivalence k Q).inverse_additive

/-- `(finDimDualEquivalence k Q).inverse` is `k`-linear. -/
instance instLinearFinDimDualEquivalenceInverse :
    (finDimDualEquivalence k Q).inverse.Linear k :=
  CategoryTheory.Equivalence.inverseLinear (R := k) (finDimDualEquivalence k Q)

/-! ### 2. Simple and Projective–Injective Contragredient Duality -/

private def pathUnop {v₁ v₂ : Qᵒᵖ} : Quiver.Path v₁ v₂ → Quiver.Path (unop v₂) (unop v₁)
  | .nil => .nil | .cons q e => e.unop.toPath.comp (pathUnop q)

private def pathOp {a b : Q} : Quiver.Path a b → Quiver.Path (op b) (op a)
  | .nil => .nil | .cons q e => (Quiver.Hom.op e).toPath.comp (pathOp q)

private theorem pathUnop_comp {v₁ v₂ v₃ : Qᵒᵖ} (p : Quiver.Path v₁ v₂) (q : Quiver.Path v₂ v₃) :
    pathUnop (p.comp q) = (pathUnop q).comp (pathUnop p) := by
  induction q with
  | nil => simp [pathUnop]
  | cons q e ih => simp only [Quiver.Path.comp_cons, pathUnop, ih, Quiver.Path.comp_assoc]

private theorem pathOp_comp {a b c : Q} (p : Quiver.Path a b) (q : Quiver.Path b c) :
    pathOp (p.comp q) = (pathOp q).comp (pathOp p) := by
  induction q with
  | nil => simp [pathOp]
  | cons q e ih => simp only [Quiver.Path.comp_cons, pathOp, ih, Quiver.Path.comp_assoc]

private theorem pathUnop_pathOp {a b : Q} (p : Quiver.Path a b) : pathUnop (pathOp p) = p := by
  induction p with | nil => rfl | cons q e ih => simp only [pathOp, pathUnop_comp, ih]; rfl

private theorem pathOp_pathUnop {v₁ v₂ : Qᵒᵖ} (p : Quiver.Path v₁ v₂) :
    pathOp (pathUnop p) = p := by
  induction p with | nil => rfl | cons q e ih => simp only [pathUnop, pathOp_comp, ih]; rfl

private theorem dualRep_map_path_apply (M : QuiverRep.{u, v, w, u} k Q) {v₁ v₂ : Qᵒᵖ}
    (p : Quiver.Path v₁ v₂) (φ : Module.Dual k (M.obj (unop v₁))) (x : M.obj (unop v₂)) :
    LinearMap.toAddHom (((dualRep M).map p).hom φ) x = φ ((M.map (pathUnop p)).hom x) := by
  induction p with
  | nil =>
    exact (congrArg (fun ψ : Module.Dual k (M.obj (unop v₁)) ↦ ψ x)
      (QuiverRep.map_nil_apply (dualRep M) v₁ φ)).trans
        (congrArg φ (QuiverRep.map_nil_apply M (unop v₁) x)).symm
  | cons q e ih =>
    rename_i v₃ v₄; let ψ : Module.Dual k (M.obj (unop v₃)) := ((dualRep M).map q).hom φ
    have hlhs : LinearMap.toAddHom (((dualRep M).map (q.cons e)).hom φ) x =
        LinearMap.toAddHom (((dualRep M).map e.toPath).hom ψ) x :=
      congrArg (fun g : (dualRep M).obj ((Paths.of Qᵒᵖ).obj v₁) ⟶
        (dualRep M).obj ((Paths.of Qᵒᵖ).obj v₄) ↦ LinearMap.toAddHom (g.hom φ) x)
          ((dualRep M).map_comp q ((Paths.of Qᵒᵖ).map e))
    rw [hlhs, dualRep_map_toPath_apply]
    exact (ih ((M.map e.unop.toPath).hom x)).trans (congrArg φ (congrArg
      (fun g : M.obj (unop v₄) ⟶ M.obj (unop v₁) ↦ g.hom x)
        (M.map_comp e.unop.toPath (pathUnop q))).symm)

/-- Contragredient dual of `simpleRep k Q i` is isomorphic to `simpleRep k Qᵒᵖ (op i)`. -/
noncomputable def dualSimpleRepIso (i : Q) :
    dualRep (simpleRep k Q i) ≅ simpleRep k Qᵒᵖ (op i) := by
  let φ0' : Module.Dual k ((simpleRep k Q i).obj ((Paths.of Q).obj i)) :=
    (simpleRepSelfEquiv k (Q := Q) i).toLinearMap
  let φ0 : (dualRep (simpleRep k Q i)).obj ((Paths.of Qᵒᵖ).obj (op i)) := φ0'
  have hφ0_gen : φ0' (simpleRepGenerator k (Q := Q) i) = 1 := simpleRepSelfEquiv_apply_generator k i
  have hφ0_ne : φ0 ≠ 0 := fun h0 ↦ one_ne_zero <| hφ0_gen.symm.trans <| by
    have h0' : φ0' = 0 := h0; rw [h0']; rfl
  have hpath : ∀ {w : Qᵒᵖ} (p : Quiver.Path (op i) w), p.length ≠ 0 →
      (dualRep (simpleRep k Q i)).map p φ0 = 0 := fun {w} p hp ↦ by
    have hlen : (pathUnop p).length ≠ 0 := fun hl ↦ by
      obtain rfl : unop w = i := Quiver.Path.eq_of_length_zero (pathUnop p) hl
      have hp0 : pathOp (pathUnop p) = .nil := by
        rw [Quiver.Path.eq_nil_of_length_zero (pathUnop p) hl]; rfl
      rw [pathOp_pathUnop] at hp0; exact hp (by rw [hp0]; rfl)
    refine LinearMap.ext fun x ↦ (dualRep_map_path_apply (simpleRep k Q i) p φ0' x).trans ?_
    have hz := simpleRep_map_eq_zero_of_length_ne_zero (k := k) (Q := Q) i (pathUnop p) hlen
    exact (congrArg φ0' (congrArg (fun g : (simpleRep k Q i).obj (unop w) ⟶
      (simpleRep k Q i).obj i ↦ g.hom x) hz)).trans (map_zero φ0')
  have hspan : Submodule.span k
      ({φ0} : Set ((dualRep (simpleRep k Q i)).obj ((Paths.of Qᵒᵖ).obj (op i)))) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun ψ ↦ Submodule.mem_span_singleton.mpr ?_
    let ψ' : Module.Dual k ((simpleRep k Q i).obj ((Paths.of Q).obj i)) := ψ
    refine ⟨ψ' (simpleRepGenerator k (Q := Q) i), LinearMap.ext fun x ↦ ?_⟩
    obtain ⟨c, rfl⟩ := exists_eq_smul_simpleRepGenerator k x
    change ψ' (simpleRepGenerator k (Q := Q) i) * φ0' (c • simpleRepGenerator k (Q := Q) i) =
      ψ' (c • simpleRepGenerator k (Q := Q) i)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφ0_gen, mul_one, mul_comm]
  have hzero : ∀ w : Qᵒᵖ, w ≠ op i → IsZero ((dualRep (simpleRep k Q i)).obj w) := fun w hw ↦ by
    have : Subsingleton ((simpleRep k Q i).obj (unop w)) := ModuleCat.subsingleton_of_isZero
      (isZero_simpleRep_obj (k := k) (Q := Q) fun h ↦ hw (unop_injective h))
    refine ModuleCat.isZero_iff_subsingleton.mpr
      ⟨fun (f g : Module.Dual k ((simpleRep k Q i).obj (unop w))) ↦ LinearMap.ext fun x ↦ ?_⟩
    change f x = g x; rw [Subsingleton.elim x 0, map_zero, map_zero]
  have : IsIso (simpleRepHom (k := k) (Q := Qᵒᵖ) (i := op i)
      (M := dualRep (simpleRep k Q i)) φ0 hpath) :=
    isIso_simpleRepHom (k := k) (Q := Qᵒᵖ) φ0 hpath hφ0_ne hspan hzero
  exact (asIso (simpleRepHom (k := k) (Q := Qᵒᵖ) (i := op i)
    (M := dualRep (simpleRep k Q i)) φ0 hpath)).symm
end GeneralDuality
section ProjInjDuality
universe u
variable {k : Type u} [Field k] {Q : Type u} [Quiver.{u} Q]
private noncomputable def dualIndecProjVertexEquiv (i : Q) (v : Qᵒᵖ) :
    Module.Dual k ((indecProjRep k Q i).obj ((Paths.of Q).obj (unop v))) ≃ₗ[k]
      (Quiver.Path (V := Qᵒᵖ) v (op i) → k) where
  toFun φ p := φ (indecProjRepBasis k i (unop v) (pathUnop p))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun α := (indecProjRepBasis k i (unop v)).constr k fun q ↦ α (pathOp q)
  left_inv φ := (indecProjRepBasis k i (unop v)).ext fun q ↦ by
    change ((indecProjRepBasis k i (unop v)).constr k
      (fun r ↦ φ (indecProjRepBasis k i (unop v) (pathUnop (pathOp r)))))
      (indecProjRepBasis k i (unop v) q) = φ (indecProjRepBasis k i (unop v) q)
    rw [Module.Basis.constr_basis, pathUnop_pathOp]
  right_inv α := funext fun r ↦ by
    change ((indecProjRepBasis k i (unop v)).constr k (fun q ↦ α (pathOp q)))
      (indecProjRepBasis k i (unop v) (pathUnop r)) = α r
    rw [Module.Basis.constr_basis, pathOp_pathUnop]

/-- Contragredient dual of `indecProjRep k Q i` is isomorphic to `indecInjRep k Qᵒᵖ (op i)`. -/
noncomputable def dualIndecProjRepIso (i : Q) :
    dualRep (indecProjRep k Q i) ≅ indecInjRep k Qᵒᵖ (op i) := by
  let f : dualRep (indecProjRep k Q i) ⟶ indecInjRep k Qᵒᵖ (op i) :=
    { app v := ModuleCat.ofHom (dualIndecProjVertexEquiv (k := k) i v).toLinearMap
      naturality {v₁ v₂} p := by
        change Qᵒᵖ at v₁ v₂; refine ModuleCat.hom_ext
          (LinearMap.ext fun (φ : Module.Dual k ((indecProjRep k Q i).obj (unop v₁))) ↦
            funext fun r ↦ ?_)
        exact ((dualRep_map_path_apply (indecProjRep k Q i) p φ
          (indecProjRepBasis k i (unop v₂) (pathUnop r))).trans (congrArg φ
            ((indecProjRep_map_basis (k := k) i (pathUnop p) (pathUnop r)).trans
              (congrArg (indecProjRepBasis k i (unop v₁)) (pathUnop_comp p r).symm)))).trans
          (indecInjRep_map_apply (k := k) (Q := Qᵒᵖ) (op i) p
            (fun q ↦ φ (indecProjRepBasis k i (unop v₁) (pathUnop q))) r).symm }
  have : IsIso f := isIso_of_bijective f fun v ↦ (dualIndecProjVertexEquiv (k := k) i v).bijective
  exact asIso f

/-- When `indecProjRep k Q i` is pointwise finite-dimensional, reflexivity gives
`indecProjRep k Q i ≅ pullOpOp (dualRep (indecInjRep k Qᵒᵖ (op i)))`. -/
noncomputable def indecProjRepIsoDualIndecInjRep (i : Q)
    (hfd : IsFinDim k Q (indecProjRep k Q i)) :
    indecProjRep k Q i ≅ pullOpOp (dualRep (indecInjRep k Qᵒᵖ (op i))) := by
  have : IsIso (doubleDualHom (indecProjRep k Q i)) :=
    (isIso_doubleDualHom_iff (indecProjRep k Q i)).mpr hfd
  exact asIso (doubleDualHom (indecProjRep k Q i)) ≪≫
    pullOpOpIso (dualMapIso (dualIndecProjRepIso (k := k) (Q := Q) i).symm)
end ProjInjDuality
end QuiverRep
/-! ### 3. Dual Annihilator Lattices and Subobject–Quotient Duality -/
namespace QuiverSubrep
section DualAnnihilator
universe u v w
variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q] {M : QuiverRep.{u, v, w, u} k Q}
/-- Dual annihilator subrepresentation `N^⊥ ≤ dualRep M` given vertexwise by `dualAnnihilator`. -/
@[expose] def dualAnnihilator (N : QuiverSubrep M) : QuiverSubrep (QuiverRep.dualRep M) where
  toSubmodule v := (N.toSubmodule (unop v)).dualAnnihilator
  map_mem {v₁ v₂} p {φ} hφ := by
    let φ' : Module.Dual k (M.obj (unop v₁)) := φ
    let ψ' : Module.Dual k (M.obj (unop v₂)) := ((QuiverRep.dualRep M).map p).hom φ'
    exact (Submodule.mem_dualAnnihilator ψ').mpr fun x hx ↦
      (QuiverRep.dualRep_map_path_apply M p φ' x).trans
        (((Submodule.mem_dualAnnihilator φ').mp hφ) _ (N.map_mem _ hx))

/-- Definitional unfolding of `N.dualAnnihilator.toSubmodule`. -/
theorem dualAnnihilator_def (N : QuiverSubrep M) :
    N.dualAnnihilator.toSubmodule = fun v : Qᵒᵖ ↦ (N.toSubmodule (unop v)).dualAnnihilator := (rfl)

/-- Vertex submodule of `N.dualAnnihilator` at `v : Qᵒᵖ`. -/
@[simp, grind =] theorem toSubmodule_dualAnnihilator (N : QuiverSubrep M) (v : Qᵒᵖ) :
    N.dualAnnihilator.toSubmodule v = (N.toSubmodule (unop v)).dualAnnihilator := (rfl)

/-- Dual coannihilator subrepresentation in `M` associated to `L ≤ dualRep M`. -/
def dualCoannihilator (L : QuiverSubrep (QuiverRep.dualRep M)) : QuiverSubrep M where
  toSubmodule a :=
    (L.toSubmodule (op a) :
      Submodule k (Module.Dual k (M.obj ((Paths.of Q).obj a)))).dualCoannihilator
  map_mem {a b} p {x} hx := by
    let La : Submodule k (Module.Dual k (M.obj ((Paths.of Q).obj a))) := L.toSubmodule (op a)
    refine (Submodule.mem_dualCoannihilator ((M.map p).hom x)).mpr fun φ hφ ↦ ?_
    have hpath := QuiverRep.dualRep_map_path_apply M (QuiverRep.pathOp p) φ x
    rw [QuiverRep.pathUnop_pathOp] at hpath
    exact hpath.symm.trans
      (((Submodule.mem_dualCoannihilator x).mp hx) _ (L.map_mem (QuiverRep.pathOp p) hφ : _ ∈ La))

/-- Definitional unfolding of `(dualCoannihilator L).toSubmodule`. -/
theorem dualCoannihilator_def (L : QuiverSubrep (QuiverRep.dualRep M)) :
    (dualCoannihilator L).toSubmodule = fun a : Q ↦
      (L.toSubmodule (op a) :
        Submodule k (Module.Dual k (M.obj ((Paths.of Q).obj a)))).dualCoannihilator := (rfl)

/-- Vertex submodule of `dualCoannihilator L` at `a : Q`. -/
@[simp, grind =] theorem toSubmodule_dualCoannihilator (L : QuiverSubrep (QuiverRep.dualRep M))
    (a : Q) : (dualCoannihilator L).toSubmodule a =
      (L.toSubmodule (op a) :
        Submodule k (Module.Dual k (M.obj ((Paths.of Q).obj a)))).dualCoannihilator := (rfl)

/-- Taking the dual coannihilator of `N.dualAnnihilator` recovers `N`. -/
@[simp, grind =] theorem dualCoannihilator_dualAnnihilator (N : QuiverSubrep M) :
    dualCoannihilator N.dualAnnihilator = N :=
  ext fun a ↦ Subspace.dualAnnihilator_dualCoannihilator_eq (W := N.toSubmodule a)

/-- For finite-dimensional `M`, `dualAnnihilator` is right-inverse to `dualCoannihilator`. -/
theorem dualAnnihilator_dualCoannihilator_of_isFinDim (hM : IsFinDim k Q M)
    (L : QuiverSubrep (QuiverRep.dualRep M)) : (dualCoannihilator L).dualAnnihilator = L := by
  ext v x; let V := M.obj ((Paths.of Q).obj (unop v))
  have : FiniteDimensional k V := isFinDim_iff.mp hM ((Paths.of Q).obj (unop v))
  let W : Subspace k (Module.Dual k V) := L.toSubmodule v
  have : FiniteDimensional k W := inferInstance
  exact SetLike.ext_iff.mp (Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)) x

/-- **Dual Annihilator Lattice Anti-Isomorphism**: `(QuiverSubrep M)ᵒᵈ ≃o QuiverSubrep (dualRep M)`
when `M` is pointwise finite-dimensional. -/
def dualAnnihilatorOrderIso (hM : IsFinDim k Q M) :
    (QuiverSubrep M)ᵒᵈ ≃o QuiverSubrep (QuiverRep.dualRep M) where
  toFun N := (OrderDual.ofDual N).dualAnnihilator
  invFun L := OrderDual.toDual (dualCoannihilator L)
  left_inv N := congrArg OrderDual.toDual (dualCoannihilator_dualAnnihilator (OrderDual.ofDual N))
  right_inv L := dualAnnihilator_dualCoannihilator_of_isFinDim hM L
  map_rel_iff' := ⟨fun h a ↦ Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp (h (op a)),
    fun h v ↦ Submodule.dualAnnihilator_anti (h (unop v))⟩

/-- Forward evaluation of `dualAnnihilatorOrderIso hM` is `dualAnnihilator`. -/
@[simp, grind =] theorem dualAnnihilatorOrderIso_apply (hM : IsFinDim k Q M)
    (N : (QuiverSubrep M)ᵒᵈ) :
    dualAnnihilatorOrderIso hM N = (OrderDual.ofDual N).dualAnnihilator := (rfl)

/-- Inverse evaluation of `dualAnnihilatorOrderIso hM` is `dualCoannihilator`. -/
@[simp, grind =] theorem ofDual_dualAnnihilatorOrderIso_symm_apply (hM : IsFinDim k Q M)
    (L : QuiverSubrep (QuiverRep.dualRep M)) :
    OrderDual.ofDual ((dualAnnihilatorOrderIso hM).symm L) = dualCoannihilator L := (rfl)

/-- Canonical isomorphism `D_Q(M / N) ≅ N^⊥` for any subrepresentation `N` of `M`. -/
noncomputable def dualQuotientRepIso (N : QuiverSubrep M) :
    QuiverRep.dualRep N.quotientRep ≅ N.dualAnnihilator.toQuiverRep := by
  let f : QuiverRep.dualRep N.quotientRep ⟶ N.dualAnnihilator.toQuiverRep :=
    { app v := ModuleCat.ofHom (N.toSubmodule (unop v)).dualQuotEquivDualAnnihilator.toLinearMap
      naturality {v₁ v₂} p := by
        change Qᵒᵖ at v₁ v₂
        refine ModuleCat.hom_ext (LinearMap.ext fun ψ ↦ Subtype.ext (LinearMap.ext fun x ↦ ?_))
        let ψ' : Module.Dual k (M.obj (unop v₁) ⧸ N.toSubmodule (unop v₁)) := ψ
        have hnat := LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom (N.mkQ.naturality (QuiverRep.pathUnop p))) x
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hnat
        have hnat' : (N.quotientRep.map (QuiverRep.pathUnop p)).hom (Submodule.Quotient.mk x) =
            Submodule.Quotient.mk ((M.map (QuiverRep.pathUnop p)).hom x) :=
          (congrArg (N.quotientRep.map (QuiverRep.pathUnop p)).hom
            (N.mkQ_app_apply (unop v₂) x).symm).trans
            (hnat.symm.trans (N.mkQ_app_apply (unop v₁) ((M.map (QuiverRep.pathUnop p)).hom x)))
        let φ₁ := (N.toSubmodule (unop v₁)).dualQuotEquivDualAnnihilator ψ'
        have h2 : LinearMap.toAddHom (N.dualAnnihilator.toQuiverRep.map p φ₁).1 x =
            ψ' (Submodule.Quotient.mk ((M.map (QuiverRep.pathUnop p)).hom x)) :=
          (congrArg (fun ξ : Module.Dual k (M.obj (unop v₂)) ↦ ξ x)
            (N.dualAnnihilator.coe_toQuiverRep_map_apply p φ₁)).trans
              (QuiverRep.dualRep_map_path_apply M p φ₁.1 x)
        exact (QuiverRep.dualRep_map_path_apply N.quotientRep p ψ'
          (Submodule.Quotient.mk x)).trans ((congrArg ψ' hnat').trans h2.symm) }
  have : IsIso f := QuiverRep.isIso_of_bijective f fun v ↦
    (N.toSubmodule (unop v)).dualQuotEquivDualAnnihilator.bijective
  exact asIso f

/-- Vertex component of `(dualQuotientRepIso N).hom` at `v : Qᵒᵖ`. -/
@[simp] theorem dualQuotientRepIso_hom_app (N : QuiverSubrep M) (v : Qᵒᵖ) :
    (dualQuotientRepIso N).hom.app ((Paths.of Qᵒᵖ).obj v) =
      ModuleCat.ofHom (N.toSubmodule (unop v)).dualQuotEquivDualAnnihilator.toLinearMap :=
  (rfl)

/-- Vertex component of `(dualQuotientRepIso N).inv` at `v : Qᵒᵖ`. -/
@[simp] theorem dualQuotientRepIso_inv_app (N : QuiverSubrep M) (v : Qᵒᵖ) :
    (dualQuotientRepIso N).inv.app ((Paths.of Qᵒᵖ).obj v) =
      ModuleCat.ofHom (N.toSubmodule (unop v)).dualQuotEquivDualAnnihilator.symm.toLinearMap := by
  let x := ((Paths.of Qᵒᵖ).obj v)
  let e := (N.toSubmodule (unop v)).dualQuotEquivDualAnnihilator
  let g : N.dualAnnihilator.toQuiverRep.obj x ⟶ (QuiverRep.dualRep N.quotientRep).obj x :=
    ModuleCat.ofHom e.symm.toLinearMap
  have h1 : (dualQuotientRepIso N).hom.app x ≫ g =
      𝟙 ((QuiverRep.dualRep N.quotientRep).obj x) := by
    rw [dualQuotientRepIso_hom_app]
    exact ModuleCat.hom_ext (LinearMap.ext fun φ ↦ e.symm_apply_apply φ)
  exact ((Category.comp_id ((dualQuotientRepIso N).inv.app x)).symm.trans
    (congrArg ((dualQuotientRepIso N).inv.app x ≫ ·) h1.symm)).trans
    (((Category.assoc ((dualQuotientRepIso N).inv.app x)
      ((dualQuotientRepIso N).hom.app x) g).symm.trans
      (congrArg (· ≫ g) ((dualQuotientRepIso N).inv_hom_id_app x))).trans (Category.id_comp g))

/-- Compatibility of `(dualQuotientRepIso N).hom` with `N.dualAnnihilator.ι` and
`dualMap N.mkQ`. -/
@[reassoc (attr := simp)] theorem dualQuotientRepIso_hom_comp_ι (N : QuiverSubrep M) :
    (dualQuotientRepIso N).hom ≫ N.dualAnnihilator.ι = QuiverRep.dualMap N.mkQ := by
  refine NatTrans.ext (funext fun (v : Qᵒᵖ) ↦ ModuleCat.hom_ext
    (LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_))
  let φ' : Module.Dual k (M.obj (unop v) ⧸ N.toSubmodule (unop v)) := φ
  have hι : (N.dualAnnihilator.ι.app v).hom
      ((N.toSubmodule (unop v)).dualQuotEquivDualAnnihilator φ') =
      ((N.toSubmodule (unop v)).dualQuotEquivDualAnnihilator φ').1 :=
    N.dualAnnihilator.ι_app_apply v ((N.toSubmodule (unop v)).dualQuotEquivDualAnnihilator φ')
  exact (congrArg (fun ξ : Module.Dual k (M.obj (unop v)) ↦ ξ x) hι).trans
    (congrArg φ' (N.mkQ_app_apply (unop v) x).symm)

/-- Compatibility of `(dualQuotientRepIso N).inv` with `dualMap N.mkQ` and
`N.dualAnnihilator.ι`. -/
@[reassoc (attr := simp)] theorem dualQuotientRepIso_inv_comp_dualMap_mkQ (N : QuiverSubrep M) :
    (dualQuotientRepIso N).inv ≫ QuiverRep.dualMap N.mkQ = N.dualAnnihilator.ι := by
  rw [← dualQuotientRepIso_hom_comp_ι, Iso.inv_hom_id_assoc]

/-- Canonical isomorphism `D_Q(N) ≅ D_Q(M) / N^⊥` for any subrepresentation `N` of `M`. -/
noncomputable def dualSubrepIsoQuotient (N : QuiverSubrep M) :
    QuiverRep.dualRep N.toQuiverRep ≅ N.dualAnnihilator.quotientRep := by
  let f : N.dualAnnihilator.quotientRep ⟶ QuiverRep.dualRep N.toQuiverRep :=
    { app v := ModuleCat.ofHom (Subspace.quotAnnihilatorEquiv (N.toSubmodule (unop v))).toLinearMap
      naturality {v₁ v₂} p := by
        change Qᵒᵖ at v₁ v₂
        let W₁ : Subspace k (M.obj ((Paths.of Q).obj (unop v₁))) := N.toSubmodule (unop v₁)
        refine ModuleCat.hom_ext (W₁.dualAnnihilator.quot_hom_ext _ _ fun φ ↦
          LinearMap.ext fun x ↦ ?_)
        let φ' : Module.Dual k (M.obj (unop v₁)) := φ
        have hq := LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom (N.dualAnnihilator.mkQ.naturality p)) φ'
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp] at hq
        have hq' : (N.dualAnnihilator.quotientRep.map p).hom (Submodule.Quotient.mk φ') =
            Submodule.Quotient.mk (((QuiverRep.dualRep M).map p).hom φ') :=
          (congrArg (N.dualAnnihilator.quotientRep.map p).hom
            (N.dualAnnihilator.mkQ_app_apply v₁ φ').symm).trans (hq.symm.trans
              (N.dualAnnihilator.mkQ_app_apply v₂ (((QuiverRep.dualRep M).map p).hom φ')))
        let ξ₁ : Module.Dual k (N.toQuiverRep.obj (unop v₁)) :=
          (Subspace.quotAnnihilatorEquiv (N.toSubmodule (unop v₁))) (Submodule.Quotient.mk φ')
        exact ((congrArg (fun z ↦ (Subspace.quotAnnihilatorEquiv (N.toSubmodule (unop v₂)) z) x)
          hq').trans (QuiverRep.dualRep_map_path_apply M p φ' x.1)).trans
            ((QuiverRep.dualRep_map_path_apply N.toQuiverRep p ξ₁ x).trans
              (congrArg φ' (N.coe_toQuiverRep_map_apply (QuiverRep.pathUnop p) x))).symm }
  have : IsIso f := QuiverRep.isIso_of_bijective f fun v ↦
    (Subspace.quotAnnihilatorEquiv (N.toSubmodule (unop v))).bijective
  exact (asIso f).symm

/-- Vertex component of `(dualSubrepIsoQuotient N).inv` at `v : Qᵒᵖ`. -/
@[simp] theorem dualSubrepIsoQuotient_inv_app (N : QuiverSubrep M) (v : Qᵒᵖ) :
    (dualSubrepIsoQuotient N).inv.app ((Paths.of Qᵒᵖ).obj v) =
      ModuleCat.ofHom (Subspace.quotAnnihilatorEquiv (N.toSubmodule (unop v))).toLinearMap :=
  (rfl)

/-- Vertex component of `(dualSubrepIsoQuotient N).hom` at `v : Qᵒᵖ`. -/
@[simp] theorem dualSubrepIsoQuotient_hom_app (N : QuiverSubrep M) (v : Qᵒᵖ) :
    (dualSubrepIsoQuotient N).hom.app ((Paths.of Qᵒᵖ).obj v) =
      ModuleCat.ofHom
        (Subspace.quotAnnihilatorEquiv (N.toSubmodule (unop v))).symm.toLinearMap := by
  let x := ((Paths.of Qᵒᵖ).obj v)
  let e := Subspace.quotAnnihilatorEquiv (N.toSubmodule (unop v))
  let g : (QuiverRep.dualRep N.toQuiverRep).obj x ⟶ N.dualAnnihilator.quotientRep.obj x :=
    ModuleCat.ofHom e.symm.toLinearMap
  have h1 : (dualSubrepIsoQuotient N).inv.app x ≫ g =
      𝟙 (N.dualAnnihilator.quotientRep.obj x) := by
    rw [dualSubrepIsoQuotient_inv_app]
    exact ModuleCat.hom_ext (LinearMap.ext fun φ ↦ e.symm_apply_apply φ)
  exact ((Category.comp_id ((dualSubrepIsoQuotient N).hom.app x)).symm.trans
    (congrArg ((dualSubrepIsoQuotient N).hom.app x ≫ ·) h1.symm)).trans
    (((Category.assoc ((dualSubrepIsoQuotient N).hom.app x)
      ((dualSubrepIsoQuotient N).inv.app x) g).symm.trans
      (congrArg (· ≫ g) ((dualSubrepIsoQuotient N).hom_inv_id_app x))).trans (Category.id_comp g))

/-- Compatibility of `(dualSubrepIsoQuotient N).inv` with `N.dualAnnihilator.mkQ` and
`dualMap N.ι`. -/
@[reassoc (attr := simp)] theorem mkQ_comp_dualSubrepIsoQuotient_inv (N : QuiverSubrep M) :
    N.dualAnnihilator.mkQ ≫ (dualSubrepIsoQuotient N).inv = QuiverRep.dualMap N.ι := by
  refine NatTrans.ext (funext fun (v : Qᵒᵖ) ↦ ModuleCat.hom_ext
    (LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_))
  let φ' : Module.Dual k (M.obj (unop v)) := φ
  have hmk : (N.dualAnnihilator.mkQ.app v).hom φ' = Submodule.Quotient.mk φ' :=
    N.dualAnnihilator.mkQ_app_apply v φ'
  exact (congrArg (fun z ↦ (Subspace.quotAnnihilatorEquiv (N.toSubmodule (unop v)) z) x)
    hmk).trans (congrArg φ' (N.ι_app_apply (unop v) x).symm)

/-- Compatibility of `(dualSubrepIsoQuotient N).hom` with `dualMap N.ι` and
`N.dualAnnihilator.mkQ`. -/
@[reassoc (attr := simp)] theorem dualMap_ι_comp_dualSubrepIsoQuotient_hom (N : QuiverSubrep M) :
    QuiverRep.dualMap N.ι ≫ (dualSubrepIsoQuotient N).hom = N.dualAnnihilator.mkQ := by
  rw [← mkQ_comp_dualSubrepIsoQuotient_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
end DualAnnihilator
end QuiverSubrep
/-! ### 4. Authentic `[Nontrivial]` Witnesses over `ℚ` -/
namespace QuiverRep
section Witnesses
private def oneLoopPathOfLength : ℕ → Quiver.Path Quiver.OneLoop.vertex Quiver.OneLoop.vertex
  | 0 => .nil | n + 1 => (oneLoopPathOfLength n).cons Quiver.OneLoop.loop

private theorem length_oneLoopPathOfLength (n : ℕ) : (oneLoopPathOfLength n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [oneLoopPathOfLength, ih]

/-- **Negative Reflexivity Witness (`OneLoop`)**: `indecProjRep ℚ Quiver.OneLoop .vertex` is
infinite-dimensional. -/
theorem not_isFinDim_indecProjRep_oneLoop_rat :
    ¬ IsFinDim.{0, 0, 0, 0} ℚ Quiver.OneLoop
      (indecProjRep.{0, 0, 0} ℚ Quiver.OneLoop .vertex) := fun hfd ↦ by
  have hv := isFinDim_iff.mp hfd (Paths.of.{0, 0} Quiver.OneLoop |>.obj .vertex)
  let b := indecProjRepBasis ℚ Quiver.OneLoop.vertex Quiver.OneLoop.vertex
  have : Finite (Quiver.Path Quiver.OneLoop.vertex Quiver.OneLoop.vertex) := by
    let _ : Module.Finite ℚ ((indecProjRep.{0, 0, 0} ℚ Quiver.OneLoop .vertex).obj .vertex) := hv
    exact Module.Finite.finite_basis b
  have : Finite ℕ := Finite.of_injective oneLoopPathOfLength fun m n hmn ↦ by
    simpa [length_oneLoopPathOfLength] using congrArg Quiver.Path.length hmn
  exact not_finite ℕ

/-- **Negative Reflexivity Witness (`OneLoop`)**: `doubleDualHom` on
`indecProjRep ℚ Quiver.OneLoop .vertex` is a monomorphism that is not an isomorphism. -/
theorem not_isIso_doubleDualHom_indecProjRep_oneLoop_rat :
    ¬ IsIso (doubleDualHom (indecProjRep.{0, 0, 0} ℚ Quiver.OneLoop .vertex)) := by
  rw [isIso_doubleDualHom_iff]; exact not_isFinDim_indecProjRep_oneLoop_rat

/-- **Positive Reflexivity Witness (`Kronecker A`)**: for finite `A` (`Unit`, `Fin 2`, etc.),
`indecProjRep ℚ (Quiver.Kronecker A) .src` is pointwise finite-dimensional. -/
theorem isFinDim_indecProjRep_kronecker_src_rat {A : Type} [Finite A] :
    IsFinDim.{0, 0, 0, 0} ℚ (Quiver.Kronecker A)
      (indecProjRep.{0, 0, 0} ℚ (Quiver.Kronecker A) .src) := by
  rw [isFinDim_iff]; intro (v : Quiver.Kronecker A); cases v with
  | src => exact Module.Finite.of_basis (indecProjRepBasis ℚ (Quiver.Kronecker.src (A := A)) .src)
  | tgt =>
    have : Finite (Quiver.Path (Quiver.Kronecker.src (A := A)) .tgt) :=
      Quiver.Kronecker.pathEquivArrow.finite_iff.mpr ‹Finite A›
    exact Module.Finite.of_basis (indecProjRepBasis ℚ (Quiver.Kronecker.src (A := A)) .tgt)

/-- **Positive Reflexivity Witness (`Kronecker A`)**: for finite `A` (`Unit`, `Fin 2`, etc.),
`doubleDualHom` on `indecProjRep ℚ (Quiver.Kronecker A) .src` is an isomorphism. -/
theorem isIso_doubleDualHom_indecProjRep_kronecker_src_rat {A : Type} [Finite A] :
    IsIso (doubleDualHom (indecProjRep.{0, 0, 0} ℚ (Quiver.Kronecker A) .src)) :=
  (isIso_doubleDualHom_iff _).mpr isFinDim_indecProjRep_kronecker_src_rat

/-- Authentic `[Nontrivial]` witnesses over `ℚ` exhibiting both reflexive (`Kronecker Unit` and
`Kronecker (Fin 2)`) and non-reflexive (`OneLoop`) nontrivial representations together with a proper
nonzero dual-annihilator subrepresentation `⊥ < N.dualAnnihilator < ⊤`. -/
theorem exists_contragredient_reflexivity_and_annihilator_witnesses :
    Nontrivial (Quiver.Kronecker Unit) ∧ Nontrivial (Quiver.Kronecker (Fin 2)) ∧
      IsIso (doubleDualHom (indecProjRep.{0, 0, 0} ℚ (Quiver.Kronecker Unit) .src)) ∧
      (∃ P : QuiverRep.{0, 0, 0, 0} ℚ Quiver.OneLoop,
        Nontrivial (P.obj (Paths.of.{0, 0} Quiver.OneLoop |>.obj .vertex)) ∧
        Mono (doubleDualHom P) ∧ ¬ IsIso (doubleDualHom P)) ∧
      (∃ (M : QuiverRep.{0, 0, 0, 0} ℚ (Quiver.Kronecker (Fin 2))) (N : QuiverSubrep M),
        Nontrivial (M.obj (Paths.of.{0, 0} (Quiver.Kronecker (Fin 2)) |>.obj .src)) ∧
        IsFinDim ℚ (Quiver.Kronecker (Fin 2)) M ∧ IsIso (doubleDualHom M) ∧
        ⊥ < N.dualAnnihilator ∧ N.dualAnnihilator < ⊤) := by
  let P := indecProjRep.{0, 0, 0} ℚ Quiver.OneLoop .vertex
  have hntP : Nontrivial (P.obj (Paths.of.{0, 0} Quiver.OneLoop |>.obj .vertex)) := by
    let b := indecProjRepBasis ℚ Quiver.OneLoop.vertex Quiver.OneLoop.vertex
    exact ⟨⟨0, b .nil, (b.ne_zero .nil).symm⟩⟩
  let f1 : Fin 2 → ℚ := fun _ ↦ 1
  let M : QuiverRep.{0, 0, 0, 0} ℚ (Quiver.Kronecker (Fin 2)) := kroneckerOneOneRep ℚ f1
  let N : QuiverSubrep M := kroneckerSinkSubrep ℚ f1
  have hMfd : IsFinDim ℚ (Quiver.Kronecker (Fin 2)) M :=
    isFinDim_iff.mpr fun w ↦ instFiniteDimensionalKroneckerOneOneRep f1 w
  let e := QuiverSubrep.dualAnnihilatorOrderIso hMfd
  have hbot : ⊥ < N.dualAnnihilator := by
    have he := e.strictMono (show OrderDual.toDual (⊤ : QuiverSubrep M) < OrderDual.toDual N from
      kroneckerSinkSubrep_lt_top f1)
    rwa [show e (OrderDual.toDual (⊤ : QuiverSubrep M)) = ⊥ from
      QuiverSubrep.ext fun _ ↦ by simp [e]] at he
  have htop : N.dualAnnihilator < ⊤ := by
    have he := e.strictMono (show OrderDual.toDual N < OrderDual.toDual (⊥ : QuiverSubrep M) from
      bot_lt_kroneckerSinkSubrep f1)
    rwa [show e (OrderDual.toDual (⊥ : QuiverSubrep M)) = ⊤ from
      QuiverSubrep.ext fun _ ↦ by simp [e]] at he
  exact ⟨⟨⟨.src, .tgt, Quiver.Kronecker.src_ne_tgt⟩⟩, ⟨⟨.src, .tgt, Quiver.Kronecker.src_ne_tgt⟩⟩,
    isIso_doubleDualHom_indecProjRep_kronecker_src_rat,
    ⟨P, hntP, inferInstance, not_isIso_doubleDualHom_indecProjRep_oneLoop_rat⟩,
    ⟨M, N, inferInstanceAs (Nontrivial ℚ), hMfd, (isIso_doubleDualHom_iff M).mpr hMfd, hbot, htop⟩⟩
end Witnesses
end QuiverRep

end TauCeti
