module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RingTheory.Almost.BasicSetup

import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Morphisms of Basic Setups and Strictness Criterion

Let `S = (V, m)` and `S' = (V', m')` be basic setups for almost mathematics. A morphism of basic
setups `BasicSetup.Hom S S'` consists of a ring homomorphism `φ : V →+* V'` such that the
extended ideal `m V'` is contained in `m'`. It is *strict* (`BasicSetup.Hom.IsStrict`) if
`m V' = m'`.

We establish identities and composition of setup morphisms, the canonical strict base-change
morphism `BasicSetup.ofAlgebra S W : S.Hom (S.baseChange W)` together with its universal
factorization equivalence `BasicSetup.Hom.baseChangeLiftEquiv`, the canonical morphism
`BasicSetup.fromZero S : (V, 0) → (V, m)` with a non-strict separation witness over `ℤ`, and the
module-level scalar-restriction and strictness theorems: scalar restriction always preserves almost
zero modules and almost isomorphisms, whereas naive scalar extension `M ↦ V' ⊗[V] M` kills every
`S`-almost-zero module if and only if the setup morphism is strict, in which case it also preserves
almost isomorphisms.

## Main declarations

- `TauCeti.Almost.BasicSetup.Hom`, `TauCeti.Almost.BasicSetup.Hom.id`,
  `TauCeti.Almost.BasicSetup.Hom.comp`, `TauCeti.Almost.BasicSetup.Hom.IsStrict`: bundled
  morphisms of basic setups, identity, composition, and strictness.
- `TauCeti.Almost.BasicSetup.ofAlgebra`, `TauCeti.Almost.BasicSetup.Hom.baseChangeLiftEquiv`,
  `TauCeti.Almost.BasicSetup.fromZero`, `TauCeti.Almost.BasicSetup.not_isStrict_fromZero_classical`,
  `TauCeti.Almost.BasicSetup.not_isStrict_fromZero_classical_int`: universal base-change morphism
  and non-strict witnesses.
- `TauCeti.Almost.BasicSetup.isAlmostZero_restrictScalars`,
  `TauCeti.Almost.BasicSetup.isAlmostIso_restrictScalars`,
  `TauCeti.Almost.BasicSetup.forall_isAlmostZero_extendScalars_iff_isStrict`,
  `TauCeti.Almost.BasicSetup.isAlmostIso_extendScalars_of_isStrict`: module-level scalar restriction
  and strictness criterion for scalar extension.
-/

public section

open CategoryTheory
open scoped ChangeOfRings

namespace TauCeti.Almost

universe u v

/-! ### Morphisms of basic setups -/

namespace BasicSetup

section SetupHom

variable {V : Type u} {V' : Type v} [CommRing V] [CommRing V']

/-- A morphism of basic setups `Φ : S.Hom S'` from `(V, m)` to `(V', m')` consists of a ring
homomorphism `ringHom : V →+* V'` such that the extended ideal `m V'` is contained in `m'`. -/
@[ext]
structure Hom (S : BasicSetup V) (S' : BasicSetup V') where
  /-- The underlying ring homomorphism `V →+* V'`. -/
  ringHom : V →+* V'
  /-- The setup ideal `m` maps into `m'` after extension of scalars (`m V' ≤ m'`). -/
  map_ideal_le : S.ideal.map ringHom ≤ S'.ideal

namespace Hom

variable {S : BasicSetup V} {S' : BasicSetup V'}

/-- Every element of `S.ideal` maps into `S'.ideal` under a morphism of basic setups. -/
theorem mem_ideal_of_mem (Φ : S.Hom S') {ε : V} (hε : ε ∈ S.ideal) :
    Φ.ringHom ε ∈ S'.ideal :=
  Φ.map_ideal_le (Ideal.mem_map_of_mem Φ.ringHom hε)

/-- The identity morphism of a basic setup `S`. -/
@[expose]
def id (S : BasicSetup V) : S.Hom S where
  ringHom := RingHom.id V
  map_ideal_le := by simp

/-- The underlying ring homomorphism of `Hom.id S` is `RingHom.id V`. -/
@[simp]
theorem id_ringHom (S : BasicSetup V) : (Hom.id S).ringHom = RingHom.id V :=
  rfl

/-- Composition of morphisms of basic setups. -/
@[expose]
def comp {V'' : Type*} [CommRing V''] {S'' : BasicSetup V''}
    (Ψ : S'.Hom S'') (Φ : S.Hom S') : S.Hom S'' where
  ringHom := Ψ.ringHom.comp Φ.ringHom
  map_ideal_le := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono Φ.map_ideal_le).trans Ψ.map_ideal_le

/-- The underlying ring homomorphism of `Ψ.comp Φ` is `Ψ.ringHom.comp Φ.ringHom`. -/
@[simp]
theorem comp_ringHom {V'' : Type*} [CommRing V''] {S'' : BasicSetup V''}
    (Ψ : S'.Hom S'') (Φ : S.Hom S') :
    (Ψ.comp Φ).ringHom = Ψ.ringHom.comp Φ.ringHom :=
  rfl

/-- Left identity law for composition of morphisms of basic setups. -/
@[simp]
theorem id_comp (Φ : S.Hom S') : (Hom.id S').comp Φ = Φ :=
  Hom.ext (RingHom.id_comp Φ.ringHom)

/-- Right identity law for composition of morphisms of basic setups. -/
@[simp]
theorem comp_id (Φ : S.Hom S') : Φ.comp (Hom.id S) = Φ :=
  Hom.ext (RingHom.comp_id Φ.ringHom)

/-- Composition of morphisms of basic setups is associative. -/
theorem comp_assoc {V₂ V₃ : Type*} [CommRing V₂] [CommRing V₃]
    {S₂ : BasicSetup V₂} {S₃ : BasicSetup V₃}
    (Θ : S₂.Hom S₃) (Ψ : S'.Hom S₂) (Φ : S.Hom S') :
    (Θ.comp Ψ).comp Φ = Θ.comp (Ψ.comp Φ) :=
  Hom.ext (RingHom.comp_assoc _ _ _)

/-- A morphism of basic setups `Φ : S.Hom S'` is *strict* if the extended ideal `m V'` equals
`m'`. -/
@[expose]
def IsStrict (Φ : S.Hom S') : Prop :=
  S.ideal.map Φ.ringHom = S'.ideal

/-- Definitional equality for `Hom.IsStrict`. -/
theorem isStrict_def (Φ : S.Hom S') :
    Φ.IsStrict = (S.ideal.map Φ.ringHom = S'.ideal) :=
  rfl

/-- A morphism of basic setups `Φ : S.Hom S'` is strict if and only if
`S.ideal.map Φ.ringHom = S'.ideal`. -/
@[grind =]
theorem isStrict_iff (Φ : S.Hom S') :
    Φ.IsStrict ↔ S.ideal.map Φ.ringHom = S'.ideal :=
  Iff.rfl

/-- The identity morphism of a basic setup is strict. -/
@[simp]
theorem isStrict_id (S : BasicSetup V) : (Hom.id S).IsStrict := by
  simp [isStrict_iff]

/-- Strict morphisms of basic setups are closed under composition. -/
theorem IsStrict.comp {V'' : Type*} [CommRing V''] {S'' : BasicSetup V''}
    {Ψ : S'.Hom S''} {Φ : S.Hom S'} (hΨ : Ψ.IsStrict) (hΦ : Φ.IsStrict) :
    (Ψ.comp Φ).IsStrict := by
  have hΦ' : S.ideal.map Φ.ringHom = S'.ideal := hΦ
  have hΨ' : S'.ideal.map Ψ.ringHom = S''.ideal := hΨ
  rw [isStrict_iff, comp_ringHom, ← Ideal.map_map, hΦ', hΨ']

end Hom

/-- For any commutative `V`-algebra `W`, `algebraMap V W` defines the canonical strict morphism of
basic setups `S.Hom (S.baseChange W)`. -/
@[expose]
def ofAlgebra (S : BasicSetup V) (W : Type*) [CommRing W] [_root_.Algebra V W] :
    S.Hom (S.baseChange W) where
  ringHom := algebraMap V W
  map_ideal_le := (S.baseChange_ideal W).ge

/-- The underlying ring homomorphism of `S.ofAlgebra W` is `algebraMap V W`. -/
@[simp]
theorem ofAlgebra_ringHom (S : BasicSetup V) (W : Type*) [CommRing W] [_root_.Algebra V W] :
    (S.ofAlgebra W).ringHom = algebraMap V W :=
  rfl

/-- The canonical base-change morphism `S.ofAlgebra W` is strict. -/
@[simp]
theorem isStrict_ofAlgebra (S : BasicSetup V) (W : Type*) [CommRing W] [_root_.Algebra V W] :
    (S.ofAlgebra W).IsStrict :=
  (S.baseChange_ideal W).symm

/-- Universal factorization of setup morphisms out of `S.baseChange W`: a ring homomorphism
`ψ : W →+* V'` defines a morphism `(S.baseChange W).Hom S'` if and only if
`ψ.comp (algebraMap V W)` defines a morphism `S.Hom S'`. -/
@[expose]
def Hom.baseChangeLiftEquiv {S : BasicSetup V} {S' : BasicSetup V'}
    {W : Type*} [CommRing W] [_root_.Algebra V W] :
    ((S.baseChange W).Hom S') ≃
      { ψ : W →+* V' // S.ideal.map (ψ.comp (algebraMap V W)) ≤ S'.ideal } where
  toFun Φ := ⟨Φ.ringHom, by
    rw [← Ideal.map_map, ← S.baseChange_ideal W]
    exact Φ.map_ideal_le⟩
  invFun ψ :=
    { ringHom := ψ.1
      map_ideal_le := by
        rw [S.baseChange_ideal W, Ideal.map_map]
        exact ψ.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `Hom.baseChangeLiftEquiv` returns the underlying ring homomorphism `Φ.ringHom`. -/
@[simp]
theorem Hom.baseChangeLiftEquiv_apply_coe {S : BasicSetup V} {S' : BasicSetup V'}
    {W : Type*} [CommRing W] [_root_.Algebra V W] (Φ : (S.baseChange W).Hom S') :
    (Hom.baseChangeLiftEquiv Φ : W →+* V') = Φ.ringHom :=
  rfl

/-- The underlying ring homomorphism of `Hom.baseChangeLiftEquiv.symm ψ` is `ψ.1`. -/
@[simp]
theorem Hom.baseChangeLiftEquiv_symm_apply_ringHom {S : BasicSetup V} {S' : BasicSetup V'}
    {W : Type*} [CommRing W] [_root_.Algebra V W]
    (ψ : { ψ : W →+* V' // S.ideal.map (ψ.comp (algebraMap V W)) ≤ S'.ideal }) :
    (Hom.baseChangeLiftEquiv.symm ψ).ringHom = ψ.1 :=
  rfl

/-- The canonical morphism of basic setups `(V, 0) → (V, m)` over `RingHom.id V`. -/
@[expose]
def fromZero (S : BasicSetup V) : (zero V).Hom S where
  ringHom := RingHom.id V
  map_ideal_le := by simp

/-- The underlying ring homomorphism of `BasicSetup.fromZero S` is `RingHom.id V`. -/
@[simp]
theorem fromZero_ringHom (S : BasicSetup V) : (fromZero S).ringHom = RingHom.id V :=
  rfl

/-- `BasicSetup.fromZero S : (V, 0) → (V, m)` is strict if and only if `S.ideal = ⊥`. -/
@[simp]
theorem isStrict_fromZero_iff (S : BasicSetup V) :
    (fromZero S).IsStrict ↔ S.ideal = ⊥ := by
  simp [Hom.isStrict_iff, eq_comm]

/-- Over a nontrivial ring `V`, `fromZero (classical V) : (V, 0) → (V, V)` is a non-strict
morphism of basic setups. -/
theorem not_isStrict_fromZero_classical [Nontrivial V] :
    ¬ (fromZero (classical V)).IsStrict := by
  simp

/-- Concrete non-strict setup morphism witness over `ℤ`: `(ℤ, 0) → (ℤ, ℤ)` is not strict. -/
theorem not_isStrict_fromZero_classical_int :
    ¬ (fromZero (classical ℤ)).IsStrict :=
  not_isStrict_fromZero_classical

/-! #### Module-level scalar restriction and strictness criterion -/

/-- Scalar restriction along a morphism of basic setups `Φ : S.Hom S'` sends `S'`-almost-zero
modules to `S`-almost-zero modules. -/
theorem isAlmostZero_restrictScalars {S : BasicSetup V} {S' : BasicSetup V'}
    (Φ : S.Hom S') {N' : ModuleCat V'} (hN' : S'.IsAlmostZero N') :
    S.IsAlmostZero ((ModuleCat.restrictScalars Φ.ringHom).obj N') :=
  isAlmostZero_iff.mpr fun ε hε x ↦ by
    rw [ModuleCat.restrictScalars.smul_def]
    exact hN'.smul_eq_zero (Φ.mem_ideal_of_mem hε) x

/-- Scalar restriction along a morphism of basic setups `Φ : S.Hom S'` preserves almost
isomorphisms. -/
theorem isAlmostIso_restrictScalars {S : BasicSetup V} {S' : BasicSetup V'}
    (Φ : S.Hom S') {M' N' : ModuleCat V'} {f : M' ⟶ N'} (hf : S'.IsAlmostIso f.hom) :
    S.IsAlmostIso ((ModuleCat.restrictScalars Φ.ringHom).map f).hom := by
  obtain ⟨hker, hcoker⟩ := isAlmostIso_iff.mp hf
  refine isAlmostIso_iff.mpr ⟨isAlmostZero_iff.mpr fun ε hε x ↦ ?_,
    isAlmostZero_iff.mpr fun ε hε y ↦ ?_⟩
  · apply Subtype.ext
    have hx : x.1 ∈ LinearMap.ker f.hom := x.2
    exact congrArg Subtype.val (hker.smul_eq_zero (Φ.mem_ideal_of_mem hε) ⟨x.1, hx⟩)
  · induction y using Submodule.Quotient.induction_on with | _ n =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    let n' : N' := n
    have hq := hcoker.smul_eq_zero (Φ.mem_ideal_of_mem hε)
      (Submodule.Quotient.mk (p := LinearMap.range f.hom) n')
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    exact hq

end SetupHom

section StrictnessCriterion

variable {V V' : Type u} [CommRing V] [CommRing V'] {S : BasicSetup V} {S' : BasicSetup V'}

/-- Naive scalar extension `M ↦ V' ⊗[V] M` sends every `S`-almost-zero `V`-module to an
`S'`-almost-zero `V'`-module if and only if the setup morphism `Φ : S.Hom S'` is strict
(`S.ideal.map Φ.ringHom = S'.ideal`). -/
theorem forall_isAlmostZero_extendScalars_iff_isStrict (Φ : S.Hom S') :
    (∀ M : ModuleCat.{u} V,
      S.IsAlmostZero M → S'.IsAlmostZero ((ModuleCat.extendScalars Φ.ringHom).obj M)) ↔
      Φ.IsStrict := by
  refine ⟨fun h ↦ ?_, fun h M hM ↦ ?_⟩
  · refine le_antisymm Φ.map_ideal_le fun y hy ↦ ?_
    let Q := ModuleCat.of V (V ⧸ S.ideal)
    let Q' := ModuleCat.of V' (V' ⧸ S.ideal.map Φ.ringHom)
    have hquot : S'.IsAlmostZero ((ModuleCat.extendScalars Φ.ringHom).obj Q) :=
      h Q S.isAlmostZero_quotient
    let t₀ : (ModuleCat.extendScalars Φ.ringHom).obj Q :=
      (1 : V') ⊗ₜ[V, Φ.ringHom] (Ideal.Quotient.mk S.ideal 1)
    have hkill : y • t₀ = 0 := hquot.smul_eq_zero hy t₀
    let r₀ : V →+* (V' ⧸ S.ideal.map Φ.ringHom) :=
      (Ideal.Quotient.mk (S.ideal.map Φ.ringHom)).comp Φ.ringHom
    have hr₀ : ∀ ε ∈ S.ideal, r₀ ε = 0 := fun ε hε ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem Φ.ringHom hε)
    let rbar : (V ⧸ S.ideal) →+* (V' ⧸ S.ideal.map Φ.ringHom) :=
      Ideal.Quotient.lift S.ideal r₀ hr₀
    let f_semi : (V ⧸ S.ideal) →ₛₗ[Φ.ringHom] (V' ⧸ S.ideal.map Φ.ringHom) :=
      { toAddHom := rbar.toAddMonoidHom.toAddHom
        map_smul' r x := by
          induction x using Quotient.inductionOn' with | _ a =>
          change rbar (Ideal.Quotient.mk S.ideal (r * a)) =
            Φ.ringHom r • rbar (Ideal.Quotient.mk S.ideal a)
          rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
          dsimp [r₀]
          rw [map_mul, map_mul, Algebra.smul_def]
          rfl }
    let f : Q ⟶ (ModuleCat.restrictScalars Φ.ringHom).obj Q' :=
      ModuleCat.semilinearMapAddEquiv Φ.ringHom Q Q' f_semi
    let F := ((ModuleCat.extendRestrictScalarsAdj Φ.ringHom).homEquiv Q Q').symm f
    have hF0 : F.hom (y • t₀) = 0 := by rw [hkill, map_zero]
    have hF1 : F.hom (y • t₀) = Ideal.Quotient.mk (S.ideal.map Φ.ringHom) y := by
      rw [map_smul]
      have happ :=
        congrArg (fun g ↦ g.hom (Ideal.Quotient.mk S.ideal 1))
          (((ModuleCat.extendRestrictScalarsAdj Φ.ringHom).homEquiv Q Q').apply_symm_apply f)
      rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply] at happ
      have ht₀ : F.hom t₀ = Submodule.Quotient.mk (p := S.ideal.map Φ.ringHom) 1 := by
        refine happ.trans ?_
        change rbar (Ideal.Quotient.mk S.ideal 1) = _
        rw [Ideal.Quotient.lift_mk]
        dsimp [r₀]
        rw [map_one]
      rw [ht₀, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rfl
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hF1.symm.trans hF0)
  · rw [isAlmostZero_iff_le_annihilator]
    have hstrict : S.ideal.map Φ.ringHom = S'.ideal := h
    rw [← hstrict]
    let := Φ.ringHom.toAlgebra
    refine (Ideal.map_mono (isAlmostZero_iff_le_annihilator.mp hM)).trans ?_
    exact TauCeti.annihilator_map_le_baseChange (R := V) (S := V') (M := M)

/-- Along a strict morphism of basic setups `Φ : S.Hom S'`, scalar extension
`ModuleCat.extendScalars Φ.ringHom` sends `S`-almost isomorphisms to `S'`-almost isomorphisms. -/
theorem isAlmostIso_extendScalars_of_isStrict {Φ : S.Hom S'} (hΦ : Φ.IsStrict)
    {M N : ModuleCat.{u} V} {f : M ⟶ N} (hf : S.IsAlmostIso f.hom) :
    S'.IsAlmostIso ((ModuleCat.extendScalars Φ.ringHom).map f).hom := by
  have hstrict : S.ideal.map Φ.ringHom = S'.ideal := hΦ
  rw [isAlmostIso_iff, isAlmostZero_iff_le_annihilator, isAlmostZero_iff_le_annihilator,
    ← hstrict, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  refine ⟨fun δ hδ ↦ ?_, fun δ hδ ↦ ?_⟩
  all_goals
    obtain ⟨g, hfg, hgf⟩ := hf.exists_comp_eq_smul_id hδ
    let g_cat : N ⟶ M := ModuleCat.ofHom (X := N) (Y := M) g
    let F := (ModuleCat.extendScalars Φ.ringHom).map f
    let G := (ModuleCat.extendScalars Φ.ringHom).map g_cat
    rw [Ideal.mem_comap, Module.mem_annihilator]
  · rintro ⟨x, hx⟩
    have hgf_cat : f ≫ g_cat = δ • 𝟙 M := ModuleCat.hom_ext hgf
    have hFG : F ≫ G = Φ.ringHom δ • 𝟙 ((ModuleCat.extendScalars Φ.ringHom).obj M) := by
      rw [← Functor.map_comp, hgf_cat, ModuleCat.extendScalars_map_smul_id]
    apply Subtype.ext
    have hval := congrArg (fun k : (ModuleCat.extendScalars Φ.ringHom).obj M ⟶
        (ModuleCat.extendScalars Φ.ringHom).obj M ↦ k.hom x) hFG
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul, ModuleCat.hom_id,
      LinearMap.smul_apply, LinearMap.id_apply] at hval
    have hx0 : F.hom x = 0 := hx
    rw [hx0, map_zero] at hval
    exact hval.symm
  · intro q
    induction q using Submodule.Quotient.induction_on with | _ n =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have hfg_cat : g_cat ≫ f = δ • 𝟙 N := ModuleCat.hom_ext hfg
    have hGF : G ≫ F = Φ.ringHom δ • 𝟙 ((ModuleCat.extendScalars Φ.ringHom).obj N) := by
      rw [← Functor.map_comp, hfg_cat, ModuleCat.extendScalars_map_smul_id]
    refine ⟨G.hom n, ?_⟩
    have hval := congrArg (fun k : (ModuleCat.extendScalars Φ.ringHom).obj N ⟶
        (ModuleCat.extendScalars Φ.ringHom).obj N ↦ k.hom n) hGF
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul, ModuleCat.hom_id,
      LinearMap.smul_apply, LinearMap.id_apply] using hval

end StrictnessCriterion

end BasicSetup

end TauCeti.Almost
