module

public import PaperLib.RingTheory.Almost.Projective.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.LinearAlgebra.Trace.Projective
public import TauCeti.RingTheory.Almost.Closed

import PaperLib.RingTheory.Almost.Projective.Finite
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable
import TauCeti.CategoryTheory.Monoidal.Closed.Basic

/-!
# Categorical Trace, Internal Hom Exactness, and Monoidal Dualizability in `Almost.Module`

This module develops the symmetric monoidal endomorphism trace associated to explicit exact
pairings, proves the four-way equivalence (`Almost.BasicSetup.tfae_isAlmostProjective`) connecting
almost projectivity to exactness of `TauCeti.Almost.Module.alHom`, proves the five-way
dualizability equivalence (`Almost.Module.tfae_isAlmostFiniteProjective_dualizable`) in
`TauCeti.Almost.Module S`, constructs the $V$-linear categorical trace `Almost.Module.trace`
compatible with `LinearMap.projectiveTrace`, and provides infinite-rank and $\mathbb{Z}$-module
separation witnesses. All results are proved under standard Lean axioms.

## Main declarations

* `CategoryTheory.exactPairingTrace`, `CategoryTheory.exactPairingTrace_def`,
  `CategoryTheory.exactPairingTrace_eq`, `CategoryTheory.exactPairingTrace_comp_comm`,
  `CategoryTheory.exactPairingTrace_id_unit`, `CategoryTheory.Functor.map_exactPairingTrace`,
  `CategoryTheory.exactPairingTraceLinear`, `CategoryTheory.exactPairingTraceLinear_apply`:
  symmetric monoidal endomorphism trace for explicit exact pairings.
* `Almost.Module.preservesEpimorphisms_alHom_iff_preservesFiniteColimits`,
  `Almost.BasicSetup.tfae_isAlmostProjective`: internal Hom exactness and four-way
  characterization of almost projectivity.
* `Almost.Module.isIso_ihomComparison_of_isFirm`,
  `Almost.Module.isIso_dualTensorIhom_toAlmost_iff`,
  `Almost.Module.nonempty_hasLeftDual_iff_nonempty_hasRightDual`,
  `Almost.Module.tfae_isAlmostFiniteProjective_dualizable`,
  `Almost.Module.nonempty_hasLeftDual_toAlmost_iff`: dual-tensor comparison and five-way
  dualizability theorem in `TauCeti.Almost.Module S`.
* `Almost.Module.trace`, `Almost.Module.trace_def`,
  `Almost.Module.trace_apply`, `Almost.Module.trace_eq_exactPairingTrace`,
  `Almost.Module.trace_comp_comm`, `Almost.Module.trace_id_unit`,
  `Almost.Module.trace_toAlmost_map_eq_projectiveTrace_smul`: categorical trace on
  dualizable almost modules and compatibility with `LinearMap.projectiveTrace`.
* `Almost.Module.finsupp_nat_isAlmostProjective_and_not_hasLeftDual`,
  `Almost.Module.exists_isAlmostProjective_and_not_isAlmostProjective_int`: separation and
  non-vacuity witnesses.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory MonoidalClosed Limits
open TensorProduct

/-! ### Symmetric monoidal endomorphism trace for explicit exact pairings -/

namespace CategoryTheory

section SymmetricTrace

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

/-- The symmetric monoidal endomorphism trace $\mathbf{1} \to \mathbf{1}$ of `f : X ⟶ X`
associated to an explicit left-dual pairing `p : ExactPairing D X`, given by closing up `D ◁ f`
between coevaluation and braided evaluation. -/
def exactPairingTrace {D X : C} (p : ExactPairing D X) (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  @ExactPairing.coevaluation C _ _ D X p ≫ D ◁ f ≫ (β_ D X).hom ≫
    @ExactPairing.evaluation C _ _ D X p

/-- Definitional formula for `CategoryTheory.exactPairingTrace`. -/
theorem exactPairingTrace_def {D X : C} (p : ExactPairing D X) (f : X ⟶ X) :
    exactPairingTrace p f =
      @ExactPairing.coevaluation C _ _ D X p ≫ D ◁ f ≫ (β_ D X).hom ≫
        @ExactPairing.evaluation C _ _ D X p :=
  (rfl)

/-- The symmetric monoidal endomorphism trace is independent of the choice of left dual
`ExactPairing D X`. -/
theorem exactPairingTrace_eq {D₁ D₂ X : C} (p₁ : ExactPairing D₁ X) (p₂ : ExactPairing D₂ X)
    (f : X ⟶ X) :
    exactPairingTrace p₁ f = exactPairingTrace p₂ f := by
  have hev : X ◁ (leftDualIso p₁ p₂).hom ≫ @ExactPairing.evaluation C _ _ D₂ X p₂ =
      @ExactPairing.evaluation C _ _ D₁ X p₁ := by
    rw [ExactPairing.leftDualIso_hom, ExactPairing.leftMate_comp_evaluation, id_whiskerRight,
      Category.id_comp]
  have hcoev : @ExactPairing.coevaluation C _ _ D₁ X p₁ ≫ (leftDualIso p₁ p₂).hom ▷ X =
      @ExactPairing.coevaluation C _ _ D₂ X p₂ := by
    have h := ExactPairing.coevaluation_comp_leftMate p₂ p₁ (𝟙 X)
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, ← ExactPairing.leftDualIso_hom] at h
    exact h
  rw [exactPairingTrace_def, exactPairingTrace_def, ← hev, ← braiding_naturality_left_assoc,
    whisker_exchange_assoc, ← Category.assoc, hcoev]

/-- Cyclicity of the symmetric monoidal trace across morphisms `f : X ⟶ Y` and `g : Y ⟶ X`
between objects equipped with explicit left-dual pairings. -/
theorem exactPairingTrace_comp_comm {D_X X D_Y Y : C} (pX : ExactPairing D_X X)
    (pY : ExactPairing D_Y Y) (f : X ⟶ Y) (g : Y ⟶ X) :
    exactPairingTrace pX (f ≫ g) = exactPairingTrace pY (g ≫ f) := by
  have hm := ExactPairing.coevaluation_comp_leftMate pY pX g
  rw [exactPairingTrace_def, exactPairingTrace_def, MonoidalCategory.whiskerLeft_comp_assoc,
    braiding_naturality_right_assoc, ← ExactPairing.leftMate_comp_evaluation pY pX g,
    ← braiding_naturality_left_assoc, whisker_exchange_assoc, ← Category.assoc, hm, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- The symmetric monoidal trace of the identity on the tensor unit `𝟙_ C` is `𝟙 (𝟙_ C)`. -/
@[simp]
theorem exactPairingTrace_id_unit :
    exactPairingTrace (inferInstance : ExactPairing (𝟙_ C) (𝟙_ C)) (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := by
  rw [exactPairingTrace_def, TauCeti.ExactPairing.unit_coevaluation,
    TauCeti.ExactPairing.unit_evaluation, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    braiding_tensorUnit_left, unitors_equal, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id]

/-- Any braided strong monoidal functor `F : C ⥤ E` preserves the symmetric monoidal endomorphism
trace up to conjugation by the monoidal unit comparisons `ε F` and `η F`. -/
theorem Functor.map_exactPairingTrace {E : Type*} [Category* E] [MonoidalCategory E]
    [SymmetricCategory E] (F : C ⥤ E) [F.Braided] {D X : C} [p : ExactPairing D X] (f : X ⟶ X) :
    exactPairingTrace (F.mapExactPairing D X) (F.map f) =
      Functor.LaxMonoidal.ε F ≫ F.map (exactPairingTrace p f) ≫ Functor.OplaxMonoidal.η F := by
  rw [exactPairingTrace_def, exactPairingTrace_def]
  simp only [Functor.mapExactPairing_coevaluation, Functor.mapExactPairing_evaluation,
    Category.assoc]
  congr 1
  have h1 : Functor.OplaxMonoidal.δ F D X ≫ F.obj D ◁ F.map f =
      F.map (D ◁ f) ≫ Functor.OplaxMonoidal.δ F D X :=
    Functor.OplaxMonoidal.δ_natural_right F D f
  have h2 : Functor.OplaxMonoidal.δ F D X ≫ (β_ (F.obj D) (F.obj X)).hom ≫
      Functor.LaxMonoidal.μ F X D = F.map (β_ D X).hom := by
    rw [← Functor.LaxBraided.braided, Functor.Monoidal.δ_μ_assoc]
  rw [reassoc_of% h1, reassoc_of% h2]
  simp only [← F.map_comp_assoc]

end SymmetricTrace

section LinearSymmetricTrace

variable (R : Type*) [Semiring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [SymmetricCategory C]

/-- In an `R`-linear symmetric monoidal category, `exactPairingTrace p` is an `R`-linear map
`(X ⟶ X) →ₗ[R] (𝟙_ C ⟶ 𝟙_ C)`. -/
def exactPairingTraceLinear {D X : C} (p : ExactPairing D X) :
    (X ⟶ X) →ₗ[R] (𝟙_ C ⟶ 𝟙_ C) where
  toFun := exactPairingTrace p
  map_add' f g := by
    simp only [exactPairingTrace_def, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
      Preadditive.comp_add]
  map_smul' r f := by
    simp only [exactPairingTrace_def, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, RingHom.id_apply]

/-- Evaluation of `CategoryTheory.exactPairingTraceLinear` recovers `exactPairingTrace`. -/
@[simp, grind =]
theorem exactPairingTraceLinear_apply {D X : C} (p : ExactPairing D X) (f : X ⟶ X) :
    exactPairingTraceLinear R p f = exactPairingTrace p f :=
  (rfl)

end LinearSymmetricTrace

end CategoryTheory

/-! ### Internal Hom exactness, dualizability, and categorical trace in `Almost.Module S` -/

namespace Almost.Module

open TauCeti.Almost (BasicSetup)
open TauCeti.Almost.Module

universe u

variable {V : Type u} [CommRing V] (S : BasicSetup V)

/-- For any almost module $X \in \mathrm{Mod}_V^a$, the internal Hom functor
$\underline{\mathrm{Hom}}(X, -) : \mathrm{Mod}_V^a \to \mathrm{Mod}_V^a$ preserves epimorphisms if
and only if it preserves finite colimits (and hence is exact). -/
theorem preservesEpimorphisms_alHom_iff_preservesFiniteColimits (X : TauCeti.Almost.Module S) :
    Functor.PreservesEpimorphisms (alHom S X) ↔ PreservesFiniteColimits (alHom S X) := by
  constructor
  · intro _
    have : (alHom S X).PreservesHomology :=
      Functor.preservesHomology_of_preservesEpis_and_kernels _
    exact Functor.preservesFiniteColimits_of_preservesHomology _
  · intro _
    have := Functor.preservesHomologyOfExact (alHom S X)
    infer_instance

private theorem alHomToAlmost_natural (P M N : ModuleCat.{u} V) (q : M ⟶ N) :
    (alHomToAlmost S P M).inv ≫
      (alHom S ((toAlmost S).obj P)).map ((toAlmost S).map q) ≫
        (alHomToAlmost S P N).hom =
      (toAlmost S).map (ModuleCat.ofHom
        (LinearMap.llcomp V (S.tilde ⊗[V] P) M N q.hom :
          (S.tilde ⊗[V] P →ₗ[V] M) →ₗ[V] (S.tilde ⊗[V] P →ₗ[V] N))) := by
  have h1 : (alHomToAlmost S P M).inv ≫
      (alHom S ((toAlmost S).obj P)).map ((toAlmost S).map q) ≫
        (alHomToAlmost S P N).hom =
      (toAlmost S).map ((homLinearEquiv S P M).toModuleIso.inv ≫
        ModuleCat.ofHom (Linear.rightComp V ((toAlmost S).obj P) ((toAlmost S).map q)) ≫
          (homLinearEquiv S P N).toModuleIso.hom) := by
    rw [alHom_map, alHomToAlmost_inv, alHomToAlmost_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← (toAlmost S).map_comp]
  rw [h1]
  congr 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun g ↦ ?_
  have hnat := homLinearEquiv_natural S (𝟙 P) q ((homLinearEquiv S P M).symm g)
  rw [CategoryTheory.Functor.map_id, Category.id_comp, LinearEquiv.apply_symm_apply,
    ModuleCat.hom_id, LinearMap.lTensor_id, LinearMap.comp_id] at hnat
  exact hnat

private theorem preservesEpimorphisms_alHom_toAlmost_iff_tilde (P : ModuleCat.{u} V) :
    Functor.PreservesEpimorphisms (alHom S ((toAlmost S).obj P)) ↔
      ∀ (M N : ModuleCat.{u} V) (q : M →ₗ[V] N), S.IsAlmostZero (N ⧸ LinearMap.range q) →
        S.IsAlmostZero ((S.tilde ⊗[V] P →ₗ[V] N) ⧸
          LinearMap.range (LinearMap.llcomp V (S.tilde ⊗[V] P) M N q :
            (S.tilde ⊗[V] P →ₗ[V] M) →ₗ[V] (S.tilde ⊗[V] P →ₗ[V] N))) := by
  let F := toAlmost S
  let R := elements S
  let H := alHom S (F.obj P)
  constructor
  · intro _ M N q hq
    have hepi : Epi (F.map (ModuleCat.ofHom q : M ⟶ N)) :=
      (epi_toAlmost_map_iff S (ModuleCat.ofHom q : M ⟶ N)).mpr hq
    have _ : Epi (H.map (F.map (ModuleCat.ofHom q : M ⟶ N))) := H.map_epi _
    have hcomm := alHomToAlmost_natural S P M N (ModuleCat.ofHom q)
    have hepi_p : Epi (F.map (ModuleCat.ofHom
        (LinearMap.llcomp V (S.tilde ⊗[V] P) M N q :
          (S.tilde ⊗[V] P →ₗ[V] M) →ₗ[V] (S.tilde ⊗[V] P →ₗ[V] N)))) := by
      rw [← hcomm]
      infer_instance
    exact (epi_toAlmost_map_iff S _).mp hepi_p
  · intro hcond
    refine ⟨fun {X Y} φ hφ ↦ ?_⟩
    let eX : F.obj (R.obj X) ≅ X := asIso ((adjElements S).counit.app X)
    let eY : F.obj (R.obj Y) ≅ Y := asIso ((adjElements S).counit.app Y)
    have hnat : F.map (R.map φ) ≫ eY.hom = eX.hom ≫ φ :=
      (adjElements S).counit.naturality φ
    have hφ' : Epi (F.map (R.map φ)) := by
      have : Epi (F.map (R.map φ) ≫ eY.hom) := by rw [hnat]; infer_instance
      have : Epi ((F.map (R.map φ) ≫ eY.hom) ≫ eY.inv) := inferInstance
      simpa using this
    have hq : S.IsAlmostZero ((R.obj Y) ⧸ LinearMap.range (R.map φ).hom) :=
      (epi_toAlmost_map_iff S (R.map φ)).mp hφ'
    have hepi_p : Epi (F.map (ModuleCat.ofHom
        (LinearMap.llcomp V (S.tilde ⊗[V] P) (R.obj X) (R.obj Y) (R.map φ).hom :
          (S.tilde ⊗[V] P →ₗ[V] R.obj X) →ₗ[V] (S.tilde ⊗[V] P →ₗ[V] R.obj Y)))) :=
      (epi_toAlmost_map_iff S _).mpr (hcond (R.obj X) (R.obj Y) (R.map φ).hom hq)
    have hcomm := alHomToAlmost_natural S P (R.obj X) (R.obj Y) (R.map φ)
    have _ : Epi (H.map (F.map (R.map φ))) := by
      have h1 : H.map (F.map (R.map φ)) =
          (alHomToAlmost S P (R.obj X)).hom ≫
            F.map (ModuleCat.ofHom (LinearMap.llcomp V (S.tilde ⊗[V] P) (R.obj X) (R.obj Y)
              (R.map φ).hom : _)) ≫
              (alHomToAlmost S P (R.obj Y)).inv := by
        dsimp [H, F]
        rw [← hcomm]
        simp
      rw [h1]
      infer_instance
    have hH_nat : H.map eX.hom ≫ H.map φ = H.map (F.map (R.map φ)) ≫ H.map eY.hom := by
      rw [← H.map_comp, ← H.map_comp, hnat]
    have : Epi (H.map eX.hom ≫ H.map φ) := by rw [hH_nat]; infer_instance
    exact epi_of_epi (H.map eX.hom) (H.map φ)

end Almost.Module

namespace Almost.BasicSetup

open TauCeti.Almost (BasicSetup)
open TauCeti.Almost.BasicSetup

universe u

variable {V : Type u} [CommRing V] (S : BasicSetup V)

/-- **Four-way characterization of almost projectivity**: for a $V$-module $P$ in universe $u$,
the following conditions are equivalent:
1. $P$ is almost projective over $S$;
2. for all $M, N \in \mathrm{Mod}_V$ and every surjective $p : M \twoheadrightarrow N$, the cokernel
   of postcomposition $\mathrm{Hom}_V(P, M) \to \mathrm{Hom}_V(P, N)$ is almost zero over $S$;
3. for all $M, N \in \mathrm{Mod}_V$, every $q : M \to N$ with almost zero cokernel, every
   $f : P \to N$, and every $\varepsilon \in \mathfrak{m}$, there exists $g : P \to M$ with
   $q \circ g = \varepsilon \cdot f$;
4. the internal Hom functor
   $\underline{\mathrm{Hom}}(P^a, -) : \mathrm{Mod}_V^a \to \mathrm{Mod}_V^a$
   preserves epimorphisms. -/
theorem tfae_isAlmostProjective (P : ModuleCat.{u} V) :
    List.TFAE
      [S.IsAlmostProjective P,
        ∀ (M N : ModuleCat.{u} V) (p : M →ₗ[V] N), Function.Surjective p →
          S.IsAlmostZero ((P →ₗ[V] N) ⧸
            LinearMap.range (LinearMap.llcomp V P M N p : (P →ₗ[V] M) →ₗ[V] (P →ₗ[V] N))),
        ∀ (M N : ModuleCat.{u} V) (q : M →ₗ[V] N), S.IsAlmostZero (N ⧸ LinearMap.range q) →
          ∀ (f : P →ₗ[V] N), ∀ ε ∈ S.ideal, ∃ g : P →ₗ[V] M, q ∘ₗ g = ε • f,
        Functor.PreservesEpimorphisms
          (TauCeti.Almost.Module.alHom S ((TauCeti.Almost.Module.toAlmost S).obj P))] := by
  tfae_have 1 ↔ 2 := by
    rw [isAlmostProjective_iff_forall_surjective_isAlmostZero_quotient]
    exact ⟨fun h M N p hp ↦ h p hp, fun h M N _ _ _ _ p hp ↦ h (.of V M) (.of V N) p hp⟩
  tfae_have 1 ↔ 3 := by
    rw [isAlmostProjective_iff_forall_isAlmostZero_quotient]
    exact ⟨fun h M N q hq f ε hε ↦ h q hq f ε hε,
      fun h M N _ _ _ _ q hq f ε hε ↦ h (.of V M) (.of V N) q hq f ε hε⟩
  tfae_have 1 ↔ 4 := by
    rw [← (S.isAlmostIso_tildeAct P).isAlmostProjective_iff,
      Almost.Module.preservesEpimorphisms_alHom_toAlmost_iff_tilde]
    exact ⟨fun hP' _ _ q hq ↦ hP'.isAlmostZero_quotient_llcomp q hq,
      fun hcond ↦ isAlmostProjective_iff_forall_surjective_isAlmostZero_quotient.mpr
        fun M N _ _ _ _ p hp ↦
          have : Subsingleton (N ⧸ LinearMap.range p) :=
            Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hp)
          hcond (.of V M) (.of V N) p S.isAlmostZero_of_subsingleton⟩
  tfae_finish

end Almost.BasicSetup

namespace Almost.Module

open TauCeti.Almost (BasicSetup)
open TauCeti.Almost.BasicSetup TauCeti.Almost.Module

universe u

variable {V : Type u} [CommRing V] (S : BasicSetup V)

/-! ### Dual-tensor comparison and five-way dualizability theorem -/

private theorem isIso_ihom_map_adjElements_unit_of_isFirm {Q : ModuleCat.{u} V} (hQ : S.IsFirm Q)
    (N : ModuleCat.{u} V) :
    IsIso ((ihom Q).map ((adjElements S).unit.app N)) := by
  let G := shriek S
  let F := toAlmost S
  let R := elements S
  let adjG : G ⊣ F := adjShriek S
  let adjR : F ⊣ R := adjElements S
  have _ : IsIso (adjG.counit.app Q) := (isIso_adjShriek_counit_app_iff S Q).mpr hQ
  let e : (Q ⟶ N) ≃ (Q ⟶ R.obj (F.obj N)) :=
    ((Iso.homCongr (asIso (adjG.counit.app Q)).symm (Iso.refl N)).trans
      (adjG.homEquiv (F.obj Q) N)).trans (adjR.homEquiv Q (F.obj N))
  have he (φ : Q ⟶ N) : e φ = φ ≫ adjR.unit.app N := by
    change adjR.homEquiv Q (F.obj N)
      (adjG.homEquiv (F.obj Q) N (adjG.counit.app Q ≫ φ)) = φ ≫ adjR.unit.app N
    have h1 : adjG.homEquiv (F.obj Q) N (adjG.counit.app Q ≫ φ) = F.map φ := by
      rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
        adjG.right_triangle_components Q, Category.id_comp]
    rw [h1, Adjunction.homEquiv_unit, ← adjR.unit_naturality]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨fun φ ψ hφψ ↦ e.injective ((he φ).trans (hφψ.trans (he ψ).symm)),
    fun χ ↦ ⟨e.symm χ, (he (e.symm χ)).symm.trans (e.apply_symm_apply χ)⟩⟩

/-- For any firm $V$-module $Q$, the internal-Hom comparison of almostification `toAlmost S` at $Q$
is a natural isomorphism. -/
theorem isIso_ihomComparison_of_isFirm (Q : ModuleCat.{u} V) (hQ : S.IsFirm Q) :
    IsIso ((toAlmost S).ihomComparison Q) := by
  let F := toAlmost S
  let R := elements S
  let adjR : F ⊣ R := adjElements S
  let β : TwoSquare (ihom Q) F F (ihom (F.obj Q)) := F.ihomComparison Q
  let γ : TwoSquare R (ihom (F.obj Q)) (ihom Q) R := mateEquiv adjR adjR β
  have hβ : β =
      mateEquiv (ihom.adjunction Q) (ihom.adjunction (F.obj Q))
        (Functor.laxCommTensorLeft F Q) := by
    ext N
    apply uncurry_injective
    rw [Functor.uncurry_ihomComparison, uncurry_eq, ← Functor.laxCommTensorLeft_app]
    exact (mateEquiv_counit (ihom.adjunction Q) (ihom.adjunction (F.obj Q))
      (Functor.laxCommTensorLeft F Q) N).symm
  have h_conj : γ =
      conjugateEquiv ((ihom.adjunction Q).comp adjR) (adjR.comp (ihom.adjunction (F.obj Q)))
        (Functor.laxCommTensorLeft F Q) := by
    dsimp only [γ]
    rw [hβ]
    exact iterated_mateEquiv_conjugateEquiv
      (ihom.adjunction Q) (ihom.adjunction (F.obj Q)) adjR adjR (Functor.laxCommTensorLeft F Q)
  have _ : IsIso (Functor.laxCommTensorLeft F Q) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    rw [Functor.laxCommTensorLeft_app]
    exact (Functor.Monoidal.μIso F Q X).isIso_hom
  have _ : IsIso γ := by rw [h_conj]; infer_instance
  rw [NatTrans.isIso_iff_isIso_app]
  intro N
  have h_eq : β = (mateEquiv adjR adjR).symm γ := ((mateEquiv adjR adjR).symm_apply_apply β).symm
  have h_app : β.app N =
      F.map ((ihom Q).map (adjR.unit.app N)) ≫
        F.map (γ.app (F.obj N)) ≫
          adjR.counit.app ((ihom (F.obj Q)).obj (F.obj N)) := by
    rw [congr_app h_eq N]
    simp [mateEquiv_symm_apply]
  have _ : IsIso ((ihom Q).map (adjR.unit.app N)) :=
    isIso_ihom_map_adjElements_unit_of_isFirm S hQ N
  rw [h_app]
  infer_instance

private theorem isIso_dualTensorIhom_congr {C : Type*} [Category* C] [MonoidalCategory C]
    {Y Y' : C} [Closed Y] [Closed Y'] (e : Y ≅ Y') (Z : C) :
    IsIso ((TauCeti.dualTensorIhom Y).app Z) ↔ IsIso ((TauCeti.dualTensorIhom Y').app Z) := by
  have _ : IsIso (MonoidalClosed.pre e.hom) := MonoidalClosed.pre_isIso e
  have hcomm : (TauCeti.dualTensorIhom Y').app Z ≫ (MonoidalClosed.pre e.hom).app Z =
      ((MonoidalClosed.pre e.hom).app (𝟙_ C) ▷ Z) ≫ (TauCeti.dualTensorIhom Y).app Z := by
    apply uncurry_injective
    rw [uncurry_eq, uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      id_tensor_pre_app_comp_ev, whisker_exchange_assoc,
      TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev]
    dsimp only [curriedTensor_obj_obj]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      ← id_tensor_pre_app_comp_ev, comp_whiskerRight_assoc,
      associator_inv_naturality_middle_assoc]
  rw [← isIso_comp_left_iff (((MonoidalClosed.pre e.hom).app (𝟙_ C)) ▷ Z), ← hcomm,
    isIso_comp_right_iff]

/-- For $P, N \in \mathrm{Mod}_V$, the categorical dual-tensor comparison
$(P^a)^\vee \otimes N^a \to \underline{\mathrm{Hom}}(P^a, N^a)$ in $\mathrm{Mod}_V^a$ is an
isomorphism if and only if the linear contraction map
$\mathrm{Hom}_V(\widetilde{\mathfrak{m}} \otimes_V P, V) \otimes_V N \to
\mathrm{Hom}_V(\widetilde{\mathfrak{m}} \otimes_V P, N)$ is an almost isomorphism over $S$. -/
theorem isIso_dualTensorIhom_toAlmost_iff (P N : ModuleCat.{u} V) :
    IsIso ((TauCeti.dualTensorIhom ((toAlmost S).obj P)).app ((toAlmost S).obj N)) ↔
      S.IsAlmostIso (M := Module.Dual V (S.tilde ⊗[V] P) ⊗[V] N)
        (N := S.tilde ⊗[V] P →ₗ[V] N) (dualTensorHom V (S.tilde ⊗[V] P) N) := by
  let F := toAlmost S
  let Q : ModuleCat.{u} V := ModuleCat.of V (S.tilde ⊗[V] P)
  have hQ : S.IsFirm Q := S.isFirm_tilde_tensor P
  have _ : IsIso (F.ihomComparison Q) := isIso_ihomComparison_of_isFirm S Q hQ
  let eQP : F.obj Q ≅ F.obj P := asIso (F.map (ModuleCat.ofHom (S.tildeAct P) : Q ⟶ P))
  rw [← isIso_dualTensorIhom_congr eQP (F.obj N)]
  have h_map := Functor.map_dualTensorIhom_app_comp_ihomComparison F Q N
  have h_rhs : IsIso (F.map ((TauCeti.dualTensorIhom Q).app N)) ↔
      IsIso ((TauCeti.dualTensorIhom (F.obj Q)).app (F.obj N)) := by
    rw [← isIso_comp_right_iff (F.map ((TauCeti.dualTensorIhom Q).app N))
      ((F.ihomComparison Q).app N), h_map, isIso_comp_left_iff, isIso_comp_left_iff]
  rw [← h_rhs]
  let d : (ihom Q).obj (𝟙_ (ModuleCat.{u} V)) ≅ ModuleCat.of V (Module.Dual V Q) :=
    ModuleCat.homLinearEquiv.toModuleIso
  let e : (ihom Q).obj N ≅ ModuleCat.of V (Q →ₗ[V] N) :=
    ModuleCat.homLinearEquiv.toModuleIso
  let φ : ModuleCat.of V (Module.Dual V Q) ⊗ N ⟶ ModuleCat.of V (Q →ₗ[V] N) :=
    ModuleCat.ofHom (dualTensorHom V Q N)
  have hEq : ((TauCeti.dualTensorIhom Q).app N : (ihom Q).obj (𝟙_ _) ⊗ N ⟶ (ihom Q).obj N) =
      (d.hom ▷ N) ≫ φ ≫ e.inv := ModuleCat.dualTensorIhom_app_eq Q N
  have hMap : F.map ((TauCeti.dualTensorIhom Q).app N) =
      F.map (d.hom ▷ N) ≫ F.map φ ≫ F.map e.inv := by
    rw [hEq, F.map_comp, F.map_comp]
  rw [hMap, isIso_comp_left_iff, isIso_comp_right_iff, isIso_toAlmost_map_iff]
  rfl

/-- In the symmetric monoidal category `TauCeti.Almost.Module S`, admitting a left dual is
equivalent to admitting a right dual. -/
theorem nonempty_hasLeftDual_iff_nonempty_hasRightDual (X : TauCeti.Almost.Module S) :
    Nonempty (HasLeftDual X) ↔ Nonempty (HasRightDual X) :=
  ⟨fun ⟨_⟩ ↦ ⟨BraidedCategory.hasRightDualOfHasLeftDual⟩,
    fun ⟨_⟩ ↦ ⟨BraidedCategory.hasLeftDualOfHasRightDual⟩⟩

/-- **Five-way dualizability equivalence in $\mathrm{Mod}_V^a$**: for $P \in \mathrm{Mod}_V$, the
following conditions are equivalent:
1. $P$ is almost finite projective over $S = (V, \mathfrak{m})$;
2. for every $N \in \mathrm{Mod}_V$, the linear contraction map
   $\mathrm{Hom}_V(\widetilde{\mathfrak{m}} \otimes_V P, V) \otimes_V N \to
   \mathrm{Hom}_V(\widetilde{\mathfrak{m}} \otimes_V P, N)$ is an almost isomorphism over $S$;
3. for every $Z \in \mathrm{Mod}_V^a$, the categorical dual-tensor comparison
   $(P^a)^\vee \otimes Z \to \underline{\mathrm{Hom}}(P^a, Z)$ is an isomorphism in
   $\mathrm{Mod}_V^a$;
4. the categorical dual-tensor comparison
   $(P^a)^\vee \otimes P^a \to \underline{\mathrm{Hom}}(P^a, P^a)$ at $P^a$ itself is an
   isomorphism;
5. $P^a$ admits a left dual (equivalently, a right dual) in $\mathrm{Mod}_V^a$. -/
theorem tfae_isAlmostFiniteProjective_dualizable (P : ModuleCat.{u} V) :
    List.TFAE
      [S.IsAlmostFiniteProjective P,
        ∀ N : ModuleCat.{u} V,
          S.IsAlmostIso (M := Module.Dual V (S.tilde ⊗[V] P) ⊗[V] N)
            (N := S.tilde ⊗[V] P →ₗ[V] N) (dualTensorHom V (S.tilde ⊗[V] P) N),
        ∀ Z : TauCeti.Almost.Module S,
          IsIso ((TauCeti.dualTensorIhom ((toAlmost S).obj P)).app Z),
        IsIso ((TauCeti.dualTensorIhom ((toAlmost S).obj P)).app ((toAlmost S).obj P)),
        Nonempty (HasLeftDual ((toAlmost S).obj P))] := by
  tfae_have 1 → 2
  | hP, N =>
    ((S.isAlmostIso_tildeAct P).isAlmostFiniteProjective_iff.mpr hP).isAlmostIso_dualTensorHom
  tfae_have 2 → 3
  | h2, Z => by
    let Y := (toAlmost S).obj P
    let N : ModuleCat.{u} V := (elements S).obj Z
    let e : (toAlmost S).obj N ≅ Z := asIso ((adjElements S).counit.app Z)
    have _ : IsIso ((TauCeti.dualTensorIhom Y).app ((toAlmost S).obj N)) :=
      (isIso_dualTensorIhom_toAlmost_iff S P N).mpr (h2 N)
    have hnat := (TauCeti.dualTensorIhom Y).naturality e.hom
    have hcomp : IsIso
        (((tensorLeft (Y ⟶[TauCeti.Almost.Module S] 𝟙_ (TauCeti.Almost.Module S))).map e.hom) ≫
          (TauCeti.dualTensorIhom Y).app Z) := by
      rw [hnat]
      infer_instance
    exact IsIso.of_isIso_comp_left
      ((tensorLeft (Y ⟶[TauCeti.Almost.Module S] 𝟙_ (TauCeti.Almost.Module S))).map e.hom)
      ((TauCeti.dualTensorIhom Y).app Z)
  tfae_have 3 → 4
  | h3 => h3 ((toAlmost S).obj P)
  tfae_have 4 ↔ 5 := (TauCeti.nonempty_hasLeftDual_iff_isIso_dualTensorIhom_app (Y :=
    (toAlmost S).obj P)).symm
  tfae_have 4 → 1
  | h4 => by
    let Q : ModuleCat.{u} V := ModuleCat.of V (S.tilde ⊗[V] P)
    have _ : HasLeftDual ((toAlmost S).obj P) :=
      { leftDual := ((toAlmost S).obj P) ⟶[TauCeti.Almost.Module S] 𝟙_ (TauCeti.Almost.Module S)
        exact := TauCeti.exactPairingOfIsIsoDualTensorIhom }
    have hZ : IsIso ((TauCeti.dualTensorIhom ((toAlmost S).obj P)).app ((toAlmost S).obj Q)) :=
      inferInstance
    have hcontr := (isIso_dualTensorIhom_toAlmost_iff S P Q).mp hZ
    exact (S.isAlmostIso_tildeAct P).isAlmostFiniteProjective_iff.mp
      (BasicSetup.isAlmostFiniteProjective_of_isAlmostIso_dualTensorHom hcontr)
  tfae_finish

/-- Convenience equivalence between almost finite projectivity of $P \in \mathrm{Mod}_V$ and
dualizability of $P^a$ in $\mathrm{Mod}_V^a$. -/
theorem nonempty_hasLeftDual_toAlmost_iff (P : ModuleCat.{u} V) :
    Nonempty (HasLeftDual ((toAlmost S).obj P)) ↔ S.IsAlmostFiniteProjective P :=
  (tfae_isAlmostFiniteProjective_dualizable S P).out 5 1

/-! ### Symmetric monoidal endomorphism trace in `Almost.Module S` -/

/-- The $V$-linear symmetric monoidal endomorphism trace
$\mathrm{Tr}_X : \mathrm{End}_{\mathrm{Mod}_V^a}(X) \to \mathrm{End}_{\mathrm{Mod}_V^a}(\mathbf{1})$
for any dualizable almost module $X \in \mathrm{Mod}_V^a$. -/
noncomputable def trace (X : TauCeti.Almost.Module S) [HasLeftDual X] :
    (X ⟶ X) →ₗ[V] (𝟙_ (TauCeti.Almost.Module S) ⟶ 𝟙_ (TauCeti.Almost.Module S)) :=
  CategoryTheory.exactPairingTraceLinear V (HasLeftDual.exact (Y := X))

/-- Definitional equality for `Almost.Module.trace`. -/
theorem trace_def (X : TauCeti.Almost.Module S) [HasLeftDual X] :
    trace S X = CategoryTheory.exactPairingTraceLinear V (HasLeftDual.exact (Y := X)) :=
  (rfl)

/-- Explicit formula for evaluating the symmetric monoidal endomorphism trace
`Almost.Module.trace S X` on an endomorphism `f : X ⟶ X`. -/
@[grind =]
theorem trace_apply (X : TauCeti.Almost.Module S) [HasLeftDual X] (f : X ⟶ X) :
    trace S X f = η_ (ᘁX) X ≫ (ᘁX) ◁ f ≫ (β_ (ᘁX) X).hom ≫ ε_ (ᘁX) X :=
  (rfl)

/-- Independence of the endomorphism trace on `TauCeti.Almost.Module S` from the choice of left
dual `ExactPairing D X`. -/
theorem trace_eq_exactPairingTrace {D X : TauCeti.Almost.Module S} [HasLeftDual X]
    (p : ExactPairing D X) (f : X ⟶ X) :
    trace S X f = CategoryTheory.exactPairingTrace p f :=
  CategoryTheory.exactPairingTrace_eq (HasLeftDual.exact (Y := X)) p f

/-- Cyclicity of the symmetric monoidal trace in `TauCeti.Almost.Module S`:
$\mathrm{Tr}_X(g \circ f) = \mathrm{Tr}_Y(f \circ g)$ (in diagrammatic composition order
`trace S X (f ≫ g) = trace S Y (g ≫ f)`). -/
theorem trace_comp_comm {X Y : TauCeti.Almost.Module S} [HasLeftDual X] [HasLeftDual Y]
    (f : X ⟶ Y) (g : Y ⟶ X) :
    trace S X (f ≫ g) = trace S Y (g ≫ f) :=
  CategoryTheory.exactPairingTrace_comp_comm _ _ f g

/-- The symmetric monoidal trace of the identity endomorphism of the unit object in
`TauCeti.Almost.Module S` is the identity of the unit object. -/
@[simp]
theorem trace_id_unit :
    trace S (𝟙_ (TauCeti.Almost.Module S)) (𝟙 (𝟙_ (TauCeti.Almost.Module S))) =
      𝟙 (𝟙_ (TauCeti.Almost.Module S)) := by
  let p : ExactPairing (𝟙_ (TauCeti.Almost.Module S)) (𝟙_ (TauCeti.Almost.Module S)) :=
    inferInstance
  rw [trace_eq_exactPairingTrace S p, CategoryTheory.exactPairingTrace_id_unit]

private theorem moduleCat_exactPairingTrace_eq_smul (P : ModuleCat.{u} V)
    [Module.Finite V P] [Module.Projective V P] (f : P ⟶ P) :
    CategoryTheory.exactPairingTrace (HasLeftDual.exact (Y := P)) f =
      LinearMap.projectiveTrace V P f.hom • 𝟙 (𝟙_ (ModuleCat.{u} V)) := by
  suffices h : ∀ g : P →ₗ[V] P,
      CategoryTheory.exactPairingTraceLinear V (HasLeftDual.exact (Y := P)) (ModuleCat.ofHom g) =
        LinearMap.projectiveTrace V P g • 𝟙 (𝟙_ (ModuleCat.{u} V)) by
    simpa [ModuleCat.ofHom_hom] using h f.hom
  intro g
  induction g using LinearMap.induction_on_smulRight with
  | smulRight φ m =>
    have hfac : ModuleCat.ofHom (φ.smulRight m) =
        (ModuleCat.ofHom φ : P ⟶ 𝟙_ (ModuleCat.{u} V)) ≫
          (ModuleCat.ofHom (LinearMap.toSpanSingleton V P m) : 𝟙_ (ModuleCat.{u} V) ⟶ P) := by
      ext x
      simp [LinearMap.toSpanSingleton_apply]
    have hcomm : (ModuleCat.ofHom (LinearMap.toSpanSingleton V P m) : 𝟙_ (ModuleCat.{u} V) ⟶ P) ≫
        (ModuleCat.ofHom φ : P ⟶ 𝟙_ (ModuleCat.{u} V)) =
        φ m • 𝟙 (𝟙_ (ModuleCat.{u} V)) := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext_ring ?_
      change φ (LinearMap.toSpanSingleton V P m (1 : V)) = (φ m • (1 : V →ₗ[V] V)) (1 : V)
      simp [LinearMap.toSpanSingleton_apply]
    rw [CategoryTheory.exactPairingTraceLinear_apply, hfac,
      CategoryTheory.exactPairingTrace_comp_comm _ (inferInstance : ExactPairing (𝟙_ _) (𝟙_ _)),
      hcomm, ← CategoryTheory.exactPairingTraceLinear_apply V, map_smul,
      CategoryTheory.exactPairingTraceLinear_apply, CategoryTheory.exactPairingTrace_id_unit,
      LinearMap.projectiveTrace_smulRight]
  | add g₁ g₂ h₁ h₂ =>
    have hadd : ModuleCat.ofHom (g₁ + g₂) = ModuleCat.ofHom g₁ + ModuleCat.ofHom g₂ := by
      ext x; simp
    rw [hadd, map_add, h₁, h₂, map_add, add_smul]

/-- Compatibility of `Almost.Module.trace` with `LinearMap.projectiveTrace`: for any finite
projective $V$-module $P$ and endomorphism $f : P \to P$, the categorical trace of $f^a$ in
$\mathrm{Mod}_V^a$ is $\mathrm{Tr}_P(f) \cdot \mathrm{id}_{\mathbf{1}}$. -/
theorem trace_toAlmost_map_eq_projectiveTrace_smul (P : Type u) [AddCommGroup P]
    [Module V P] [Module.Finite V P] [Module.Projective V P]
    [HasLeftDual ((toAlmost S).obj (ModuleCat.of V P))] (f : P →ₗ[V] P) :
    trace S ((toAlmost S).obj (ModuleCat.of V P)) ((toAlmost S).map (ModuleCat.ofHom f)) =
      LinearMap.projectiveTrace V P f • 𝟙 (𝟙_ (TauCeti.Almost.Module S)) := by
  let PM : ModuleCat.{u} V := ModuleCat.of V P
  have htr : LinearMap.projectiveTrace V PM f = LinearMap.projectiveTrace V P f := rfl
  rw [trace_eq_exactPairingTrace S ((toAlmost S).mapExactPairing (ᘁPM) PM),
    Functor.map_exactPairingTrace (toAlmost S) (ModuleCat.ofHom f),
    moduleCat_exactPairingTrace_eq_smul, ModuleCat.hom_ofHom, Functor.map_smul,
    CategoryTheory.Functor.map_id, htr, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Functor.Monoidal.ε_η]

/-! ### Infinite-rank separation witness and non-vacuity witnesses -/

/-- **Infinite-rank separation witness**: whenever $\mathfrak{m} \ne 0$, the countable free
$V$-module $P = \mathbb{N} \to_0 V$ is almost projective over $S$ and flat over $V$, yet $P$ is not
almost finite projective over $S$ and $P^a$ is not dualizable in $\mathrm{Mod}_V^a$. -/
theorem finsupp_nat_isAlmostProjective_and_not_hasLeftDual (hS : S.ideal ≠ ⊥) :
    S.IsAlmostProjective (ℕ →₀ V) ∧ Module.Flat V (ℕ →₀ V) ∧
      ¬ S.IsAlmostFiniteProjective (ℕ →₀ V) ∧
      ¬ Nonempty (HasLeftDual ((toAlmost S).obj (ModuleCat.of V (ℕ →₀ V)))) := by
  refine ⟨BasicSetup.isAlmostProjective_of_projective S (ℕ →₀ V), inferInstance,
    BasicSetup.not_isAlmostFiniteProjective_finsupp_nat hS, ?_⟩
  rw [nonempty_hasLeftDual_toAlmost_iff]
  exact BasicSetup.not_isAlmostFiniteProjective_finsupp_nat hS

/-- Non-vacuity and non-tautology witness on $\mathbb{Z}$: over the classical setup
$(\mathbb{Z}, \mathbb{Z})$, the module $\mathbb{Z}$ is almost projective while
$\mathbb{Z} / 2\mathbb{Z}$
is not almost projective. -/
theorem exists_isAlmostProjective_and_not_isAlmostProjective_int :
    (BasicSetup.classical ℤ).IsAlmostProjective ℤ ∧
      ¬ (BasicSetup.classical ℤ).IsAlmostProjective (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) := by
  refine ⟨BasicSetup.isAlmostProjective_of_projective _ ℤ, ?_⟩
  rw [BasicSetup.isAlmostProjective_classical_iff]
  intro hproj
  let I := Ideal.span ({(2 : ℤ)} : Set ℤ)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property I.mkQ LinearMap.id
    (Submodule.mkQ_surjective I)
  have h2 : (2 : ℤ) • (Submodule.Quotient.mk 1 : ℤ ⧸ I) = 0 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton_self 2
  have hg0 : (2 : ℤ) * g (Submodule.Quotient.mk 1) = 0 := by
    have := congrArg g h2
    rwa [map_smul, map_zero, smul_eq_mul] at this
  have hg1 : g (Submodule.Quotient.mk 1) = 0 := (mul_eq_zero.mp hg0).resolve_left (by decide)
  have hmk := LinearMap.congr_fun hg (Submodule.Quotient.mk 1)
  rw [LinearMap.comp_apply, hg1, map_zero, LinearMap.id_apply] at hmk
  have h1mem : (1 : ℤ) ∈ I := (Submodule.Quotient.mk_eq_zero I).mp hmk.symm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1mem
  omega

end Almost.Module
