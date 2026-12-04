module

public import PaperLib.RingTheory.OreLocalization.ConductorIdeal
public import Mathlib.Order.PFilter

import TauCeti.Algebra.Module.Submodule.Quotient

/-!
# Subquotients, Gabriel Filters, Gabriel Overrings, and Goodearl's Localization Theory

This module develops right-module subquotients (`subquotient`, `simpleSubquotientClasses`), Gabriel
filters of right ideals (`gabrielFilter`), torsion-theoretic Gabriel overrings (`gabrielOverring`)
inside `GoldieQuotient`, Goodearl's strict order-reversal theorem (`gabrielOverring_strictAnti`),
injectivity and uncountability of intermediate Gabriel overrings, and the non-finite generation of
`GoldieQuotient` over right hereditary Noetherian domains with infinitely many simple right module
classes.

## Main declarations

- `subquotient`, `subquotientBotLeftEquiv`, `subquotientInfEquiv`, `subquotientEquivOfSupInfEq`,
  `subquotientEquivOfInfLe`: right $R$-module subquotients $B / (A \cap B)$ and canonical right
  $R$-linear equivalences.
- `simpleSubquotientClasses`, `mem_simpleSubquotientClasses_iff`,
  `mk_mem_simpleSubquotientClasses_quotient`, `simpleSubquotientClasses_eq_union`,
  `finite_simpleSubquotientClasses_of_isFiniteLength`: simple subquotient classes, functoriality,
  short-exact additivity, and finiteness under `IsFiniteLength`.
- `gabrielFilter`, `mem_gabrielFilter_iff`, `maximalRightIdeal_mem_gabrielFilter_iff`,
  `isPFilter_gabrielFilter`: Gabriel filters $\mathcal{F}_X$ and order-filter structure.
- `gabrielOverring`, `mem_gabrielOverring_iff`, `range_numeratorRingHom_subset_gabrielOverring`,
  `gabrielOverring_anti`, `gabrielOverring_empty`, `gabrielOverring_univ`,
  `coe_gabrielOverring_univ`: Gabriel overrings $R_X \le Q(R)$, boundary evaluations, and concrete
  witnesses on $\mathbb{Z}$.
- `gabrielOverring_strictAnti`, `gabrielOverring_injective`,
  `not_countable_intermediateSubring_of_hasInfinitelyManySimpleRightModules`,
  `top_ne_subringClosure_range_union_finset`, `not_fg_top_goldieQuotient`,
  `not_fg_top_subalgebra_goldieQuotient`, `not_finiteType_goldieQuotient`,
  `not_finiteType_center_goldieQuotient`: Goodearl's strict order-reversal theorem, uncountability
  of intermediate overrings, and non-finite generation of `GoldieQuotient`.
-/

@[expose] public section

open scoped nonZeroDivisors

section SubquotientAndFiniteSimpleClasses

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]

/-- The subquotient right $R$-module $B / (A \cap B)$ associated to submodules $A, B \le M$. -/
abbrev subquotient (A B : Submodule Rᵐᵒᵖ M) : Type _ :=
  B ⧸ A.comap B.subtype

/-- `subquotient A B` is a subsingleton if and only if $B \le A$. -/
theorem subsingleton_subquotient_iff {A B : Submodule Rᵐᵒᵖ M} :
    Subsingleton (subquotient A B) ↔ B ≤ A := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  exact ⟨fun h b hb ↦ h (Submodule.mem_top (x := ⟨b, hb⟩)), fun h ⟨_, hb⟩ _ ↦ h hb⟩

/-- Canonical right $R$-linear isomorphism $B / (\bot \cap B) \simeq_R B$. -/
noncomputable def subquotientBotLeftEquiv (B : Submodule Rᵐᵒᵖ M) :
    subquotient ⊥ B ≃ₗ[Rᵐᵒᵖ] B :=
  Submodule.quotEquivOfEqBot ((⊥ : Submodule Rᵐᵒᵖ M).comap B.subtype) (by ext; simp)

/-- Evaluation of `subquotientBotLeftEquiv` on a quotient class `Submodule.Quotient.mk b`. -/
@[simp]
theorem subquotientBotLeftEquiv_mk (B : Submodule Rᵐᵒᵖ M) (b : B) :
    subquotientBotLeftEquiv B (Submodule.Quotient.mk b) = b :=
  Submodule.quotEquivOfEqBot_apply_mk _ _ b

/-- Inverse evaluation of `subquotientBotLeftEquiv` on `b : B`. -/
@[simp]
theorem subquotientBotLeftEquiv_symm_apply (B : Submodule Rᵐᵒᵖ M) (b : B) :
    (subquotientBotLeftEquiv B).symm b = Submodule.Quotient.mk b := rfl

/-- Canonical right $R$-linear isomorphism
$\mathrm{sq}(A \sqcap B, B) \simeq_R \mathrm{sq}(A, B)$. -/
noncomputable def subquotientInfEquiv (A B : Submodule Rᵐᵒᵖ M) :
    subquotient (A ⊓ B) B ≃ₗ[Rᵐᵒᵖ] subquotient A B :=
  Submodule.quotEquivOfEq ((A ⊓ B).comap B.subtype) (A.comap B.subtype) (by ext; simp)

/-- Evaluation of `subquotientInfEquiv` on `Submodule.Quotient.mk b`. -/
@[simp]
theorem subquotientInfEquiv_mk (A B : Submodule Rᵐᵒᵖ M) (b : B) :
    subquotientInfEquiv A B (Submodule.Quotient.mk b) = Submodule.Quotient.mk b := rfl

/-- Inverse evaluation of `subquotientInfEquiv` on `Submodule.Quotient.mk b`. -/
@[simp]
theorem subquotientInfEquiv_symm_mk (A B : Submodule Rᵐᵒᵖ M) (b : B) :
    (subquotientInfEquiv A B).symm (Submodule.Quotient.mk b) = Submodule.Quotient.mk b := rfl

/-- Second isomorphism right $R$-linear equivalence for subquotients: when $A \sqcup (B \sqcap K) =
B$, inclusion $B \sqcap K \hookrightarrow B$ induces
$\mathrm{sq}(A \sqcap K, B \sqcap K) \simeq_R \mathrm{sq}(A, B)$. -/
noncomputable def subquotientEquivOfSupInfEq (K : Submodule Rᵐᵒᵖ M) {A B : Submodule Rᵐᵒᵖ M}
    (hsup : A ⊔ B ⊓ K = B) :
    subquotient (A.comap K.subtype) (B.comap K.subtype) ≃ₗ[Rᵐᵒᵖ] subquotient A B := by
  let incl : B.comap K.subtype →ₗ[Rᵐᵒᵖ] B :=
    (K.subtype.comp (B.comap K.subtype).subtype).codRestrict B fun y ↦ Submodule.mem_comap.mp y.2
  let f : B.comap K.subtype →ₗ[Rᵐᵒᵖ] subquotient A B := (A.comap B.subtype).mkQ.comp incl
  have hf_apply : ∀ z : B.comap K.subtype,
      f z = Submodule.Quotient.mk ⟨z.1.1, Submodule.mem_comap.mp z.2⟩ := fun _ ↦ rfl
  have hf_surj : Function.Surjective f := by
    rintro ⟨⟨b, hbB⟩⟩
    have hb' : b ∈ A ⊔ B ⊓ K := by rwa [hsup]
    rcases Submodule.mem_sup.mp hb' with ⟨a, haA, y, ⟨hyB, hyK⟩, rfl⟩
    let z : B.comap K.subtype := ⟨⟨y, hyK⟩, Submodule.mem_comap.mpr hyB⟩
    refine ⟨z, ?_⟩
    rw [hf_apply]
    refine (Submodule.Quotient.eq (A.comap B.subtype)).mpr (Submodule.mem_comap.mpr ?_)
    have hsub : (((⟨z.1.1, Submodule.mem_comap.mp z.2⟩ : B) - ⟨a + y, hbB⟩ : B) : M) = -a :=
      sub_add_cancel_right y a
    rw [Submodule.coe_subtype, hsub]
    exact neg_mem haA
  have hf_ker : LinearMap.ker f = (A.comap K.subtype).comap (B.comap K.subtype).subtype := by
    ext ⟨⟨y, hyK⟩, hyB⟩
    rw [LinearMap.mem_ker, hf_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  exact (Submodule.quotEquivOfEq _ _ hf_ker).symm.trans
    (LinearMap.quotKerEquivOfSurjective f hf_surj)

/-- Evaluation of `subquotientEquivOfSupInfEq` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp]
theorem subquotientEquivOfSupInfEq_mk (K : Submodule Rᵐᵒᵖ M) {A B : Submodule Rᵐᵒᵖ M}
    (hsup : A ⊔ B ⊓ K = B) (x : B.comap K.subtype) :
    subquotientEquivOfSupInfEq K hsup (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x.1.1, x.2⟩ := rfl

/-- Inverse evaluation of `subquotientEquivOfSupInfEq` on a quotient class. -/
@[simp]
theorem subquotientEquivOfSupInfEq_symm_mk (K : Submodule Rᵐᵒᵖ M) {A B : Submodule Rᵐᵒᵖ M}
    (hsup : A ⊔ B ⊓ K = B) (x : B.comap K.subtype) :
    (subquotientEquivOfSupInfEq K hsup).symm (Submodule.Quotient.mk ⟨x.1.1, x.2⟩) =
      Submodule.Quotient.mk x :=
  (subquotientEquivOfSupInfEq K hsup).injective (by simp)

/-- Third isomorphism right $R$-linear equivalence for subquotients: when $A \le B$ and
$B \sqcap K \le A$, the projection $M \to_R M / K$ induces
$\mathrm{sq}(A, B) \simeq_R \mathrm{sq}(\pi_K(A), \pi_K(B))$. -/
noncomputable def subquotientEquivOfInfLe (K : Submodule Rᵐᵒᵖ M) {A B : Submodule Rᵐᵒᵖ M}
    (hAB : A ≤ B) (hinf : B ⊓ K ≤ A) :
    subquotient A B ≃ₗ[Rᵐᵒᵖ] subquotient (A.map K.mkQ) (B.map K.mkQ) := by
  let QA := A.map K.mkQ
  let QB := B.map K.mkQ
  let proj : B →ₗ[Rᵐᵒᵖ] QB := (K.mkQ.comp B.subtype).codRestrict QB fun b ↦ ⟨b.1, b.2, rfl⟩
  let g : B →ₗ[Rᵐᵒᵖ] subquotient QA QB := (QA.comap QB.subtype).mkQ.comp proj
  have hg_surj : Function.Surjective g := by
    rintro ⟨⟨_, ⟨b, hbB, rfl⟩⟩⟩
    exact ⟨⟨b, hbB⟩, rfl⟩
  have hg_ker : LinearMap.ker g = A.comap B.subtype := by
    ext ⟨b, hbB⟩
    simp only [g, proj, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map,
      QA, QB]
    refine ⟨fun ⟨a, haA, hab⟩ ↦ ?_, fun hbA ↦ ⟨b, hbA, rfl⟩⟩
    have hbn : b - a ∈ K := (Submodule.Quotient.eq K).mp hab.symm
    have hbaA : b - a ∈ A := hinf ⟨sub_mem hbB (hAB haA), hbn⟩
    simpa using add_mem hbaA haA
  exact (Submodule.quotEquivOfEq _ _ hg_ker).symm.trans
    (LinearMap.quotKerEquivOfSurjective g hg_surj)

/-- Evaluation of `subquotientEquivOfInfLe` on `Submodule.Quotient.mk b`. -/
@[simp]
theorem subquotientEquivOfInfLe_mk (K : Submodule Rᵐᵒᵖ M) {A B : Submodule Rᵐᵒᵖ M}
    (hAB : A ≤ B) (hinf : B ⊓ K ≤ A) (b : B) :
    subquotientEquivOfInfLe K hAB hinf (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk b.1, b.1, b.2, rfl⟩ := rfl

/-- Inverse evaluation of `subquotientEquivOfInfLe` on a projected quotient class. -/
@[simp]
theorem subquotientEquivOfInfLe_symm_mk (K : Submodule Rᵐᵒᵖ M) {A B : Submodule Rᵐᵒᵖ M}
    (hAB : A ≤ B) (hinf : B ⊓ K ≤ A) (b : B) :
    (subquotientEquivOfInfLe K hAB hinf).symm
      (Submodule.Quotient.mk ⟨Submodule.Quotient.mk b.1, b.1, b.2, rfl⟩) =
        Submodule.Quotient.mk b :=
  (subquotientEquivOfInfLe K hAB hinf).injective (by simp)

variable (R M) in
/-- The set $\mathcal{C}_R(M)$ of isomorphism classes of simple right $R$-modules occurring as
subquotients $\mathrm{sq}(A, B)$ for submodules $A \le B \le M$. -/
def simpleSubquotientClasses : Set (SimpleRightModuleClass R) :=
  {c | ∃ (A B : Submodule Rᵐᵒᵖ M) (m : MaximalRightIdeal R),
    A ≤ B ∧ SimpleRightModuleClass.mk m = c ∧ Nonempty (subquotient A B ≃ₗ[Rᵐᵒᵖ] (R ⧸ m.1))}

variable (R M) in
/-- Definitional unfolding of `simpleSubquotientClasses`. -/
theorem simpleSubquotientClasses_def :
    simpleSubquotientClasses R M =
      {c | ∃ (A B : Submodule Rᵐᵒᵖ M) (m : MaximalRightIdeal R),
        A ≤ B ∧ SimpleRightModuleClass.mk m = c ∧
          Nonempty (subquotient A B ≃ₗ[Rᵐᵒᵖ] (R ⧸ m.1))} := rfl

/-- Membership criterion for `simpleSubquotientClasses R M`. -/
@[grind =]
theorem mem_simpleSubquotientClasses_iff {c : SimpleRightModuleClass R} :
    c ∈ simpleSubquotientClasses R M ↔
      ∃ (A B : Submodule Rᵐᵒᵖ M) (m : MaximalRightIdeal R),
        A ≤ B ∧ SimpleRightModuleClass.mk m = c ∧
          Nonempty (subquotient A B ≃ₗ[Rᵐᵒᵖ] (R ⧸ m.1)) := Iff.rfl

/-- If $\mathrm{sq}(A, B) \simeq_R R / \mathfrak{m}$ for a maximal right ideal $\mathfrak{m}$, then
$A \sqcap B \ne B$ (`A.comap B.subtype ≠ ⊤`). -/
theorem comap_subtype_ne_top_of_equiv_maximal {A B : Submodule Rᵐᵒᵖ M} {m : MaximalRightIdeal R}
    (e : subquotient A B ≃ₗ[Rᵐᵒᵖ] (R ⧸ m.1)) : A.comap B.subtype ≠ ⊤ := fun htop ↦ by
  have : Subsingleton (subquotient A B) := Submodule.Quotient.subsingleton_iff.mpr htop
  have : Subsingleton (R ⧸ m.1) := e.symm.toEquiv.subsingleton
  exact (isSimpleModule_iff_isCoatom.mp m.2).1 (Submodule.Quotient.subsingleton_iff.mp this)

/-- A subsingleton right $R$-module has empty `simpleSubquotientClasses`. -/
theorem simpleSubquotientClasses_eq_empty_of_subsingleton [Subsingleton M] :
    simpleSubquotientClasses R M = ∅ := by
  ext c
  refine ⟨fun ⟨A, B, m, _, _, ⟨e⟩⟩ ↦ ?_, False.elim⟩
  have hBA : B ≤ A := fun b _ ↦ Subsingleton.elim b 0 ▸ zero_mem A
  have : Subsingleton (subquotient A B) := subsingleton_subquotient_iff.mpr hBA
  exact comap_subtype_ne_top_of_equiv_maximal e (Submodule.Quotient.subsingleton_iff.mp this)

/-- Every simple subquotient class of $M$ occurs in $K$ or in $M / K$ for any $K \le M$. -/
theorem simpleSubquotientClasses_subset_union (K : Submodule Rᵐᵒᵖ M) :
    simpleSubquotientClasses R M ⊆
      simpleSubquotientClasses R K ∪ simpleSubquotientClasses R (M ⧸ K) := by
  rintro _ ⟨A, B, m, hAB, rfl, ⟨e⟩⟩
  have : IsSimpleModule Rᵐᵒᵖ (R ⧸ m.1) := m.2
  have hCoatom : IsCoatom (A.comap B.subtype) :=
    isSimpleModule_iff_isCoatom.mp (IsSimpleModule.congr e)
  rcases hCoatom.le_iff.mp (Submodule.comap_mono (le_sup_left : A ≤ A ⊔ B ⊓ K)) with htop | heq
  · left
    have hsup : A ⊔ B ⊓ K = B := by
      refine le_antisymm (sup_le hAB inf_le_left) fun b hb ↦ ?_
      have : (⟨b, hb⟩ : B) ∈ (⊤ : Submodule Rᵐᵒᵖ B) := Submodule.mem_top
      rwa [← htop] at this
    exact ⟨A.comap K.subtype, B.comap K.subtype, m, Submodule.comap_mono hAB, rfl,
      ⟨(subquotientEquivOfSupInfEq K hsup).trans e⟩⟩
  · right
    have hinf : B ⊓ K ≤ A := fun x ⟨hxB, hxK⟩ ↦ by
      have hx : (⟨x, hxB⟩ : B) ∈ (A ⊔ B ⊓ K).comap B.subtype := Submodule.mem_sup_right ⟨hxB, hxK⟩
      rwa [heq] at hx
    exact ⟨A.map K.mkQ, B.map K.mkQ, m, Submodule.map_mono hAB, rfl,
      ⟨(subquotientEquivOfInfLe K hAB hinf).symm.trans e⟩⟩

/-- Injective right $R$-linear maps preserve `simpleSubquotientClasses`. -/
theorem simpleSubquotientClasses_le_of_injective (f : M →ₗ[Rᵐᵒᵖ] N) (hf : Function.Injective f) :
    simpleSubquotientClasses R M ⊆ simpleSubquotientClasses R N := by
  rintro _ ⟨A, B, m, hAB, rfl, ⟨e⟩⟩
  exact ⟨A.map f, B.map f, m, Submodule.map_mono hAB, rfl,
    ⟨(f.mapSubquotientEquivOfInjective hf A B).trans e⟩⟩

/-- Surjective right $R$-linear maps reflect `simpleSubquotientClasses`. -/
theorem simpleSubquotientClasses_le_of_surjective (g : M →ₗ[Rᵐᵒᵖ] N) (hg : Function.Surjective g) :
    simpleSubquotientClasses R N ⊆ simpleSubquotientClasses R M := by
  rintro _ ⟨A, B, m, hAB, rfl, ⟨e⟩⟩
  exact ⟨A.comap g, B.comap g, m, Submodule.comap_mono hAB, rfl,
    ⟨(g.comapSubquotientEquivOfSurjective hg A B).trans e⟩⟩

/-- Right $R$-linear equivalences preserve `simpleSubquotientClasses`. -/
theorem LinearEquiv.simpleSubquotientClasses_eq (e : M ≃ₗ[Rᵐᵒᵖ] N) :
    simpleSubquotientClasses R M = simpleSubquotientClasses R N :=
  Set.Subset.antisymm
    (simpleSubquotientClasses_le_of_injective e.toLinearMap e.injective)
    (simpleSubquotientClasses_le_of_surjective e.toLinearMap e.surjective)

/-- Jordan–Hölder additivity of `simpleSubquotientClasses` on extensions:
$\mathcal{C}_R(M) = \mathcal{C}_R(K) \cup \mathcal{C}_R(M / K)$. -/
theorem simpleSubquotientClasses_eq_union (K : Submodule Rᵐᵒᵖ M) :
    simpleSubquotientClasses R M =
      simpleSubquotientClasses R K ∪ simpleSubquotientClasses R (M ⧸ K) :=
  Set.Subset.antisymm (simpleSubquotientClasses_subset_union K)
    (Set.union_subset
      (simpleSubquotientClasses_le_of_injective K.subtype K.injective_subtype)
      (simpleSubquotientClasses_le_of_surjective K.mkQ (Submodule.mkQ_surjective K)))

/-- If $\varphi : I_2 \to_R R / I_1$ satisfies $\ker \varphi \subseteq J$, then
$\mathcal{C}_R(R / J) \subseteq \mathcal{C}_R(R / I_1) \cup \mathcal{C}_R(R / I_2)$. -/
theorem simpleSubquotientClasses_quotient_subset_union_of_hom
    {I₁ I₂ J : Submodule Rᵐᵒᵖ R} (φ : I₂ →ₗ[Rᵐᵒᵖ] R ⧸ I₁)
    (hker : ∀ x : I₂, φ x = 0 → (x : R) ∈ J) :
    simpleSubquotientClasses R (R ⧸ J) ⊆
      simpleSubquotientClasses R (R ⧸ I₁) ∪ simpleSubquotientClasses R (R ⧸ I₂) := by
  let K : Submodule Rᵐᵒᵖ (R ⧸ J) := I₂.map J.mkQ
  refine (simpleSubquotientClasses_subset_union K).trans (Set.union_subset_union ?_ ?_)
  · let p : I₂ →ₗ[Rᵐᵒᵖ] K :=
      (J.mkQ.comp I₂.subtype).codRestrict K fun x ↦ Submodule.mem_map_of_mem x.2
    have hp_le : LinearMap.ker φ ≤ LinearMap.ker p := fun x hx ↦
      Subtype.ext ((Submodule.Quotient.mk_eq_zero J).mpr (hker x hx))
    have hp_surj : Function.Surjective (Submodule.liftQ (LinearMap.ker φ) p hp_le) := by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩
      exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩
    let ι : (I₂ ⧸ LinearMap.ker φ) →ₗ[Rᵐᵒᵖ] R ⧸ I₁ :=
      (LinearMap.range φ).subtype.comp (LinearMap.quotKerEquivRange φ).toLinearMap
    have hι_inj : Function.Injective ι :=
      Subtype.val_injective.comp (LinearMap.quotKerEquivRange φ).injective
    exact (simpleSubquotientClasses_le_of_surjective _ hp_surj).trans
      (simpleSubquotientClasses_le_of_injective ι hι_inj)
  · have hq_le : I₂ ≤ LinearMap.ker (K.mkQ.comp J.mkQ) := fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨x, hx, rfl⟩
    have hq_surj : Function.Surjective (Submodule.liftQ I₂ (K.mkQ.comp J.mkQ) hq_le) := by
      rintro ⟨⟨x⟩⟩
      exact ⟨Submodule.Quotient.mk x, rfl⟩
    exact simpleSubquotientClasses_le_of_surjective _ hq_surj

/-- A simple right $R$-module has at most one simple subquotient isomorphism class. -/
theorem simpleSubquotientClasses_subsingleton_of_isSimpleModule [IsSimpleModule Rᵐᵒᵖ M] :
    (simpleSubquotientClasses R M).Subsingleton := by
  rintro _ ⟨A₁, B₁, m₁, _, rfl, ⟨e₁⟩⟩ _ ⟨A₂, B₂, m₂, _, rfl, ⟨e₂⟩⟩
  have hne₁ := comap_subtype_ne_top_of_equiv_maximal e₁
  have hne₂ := comap_subtype_ne_top_of_equiv_maximal e₂
  have hA₁ : A₁ = ⊥ := (eq_bot_or_eq_top A₁).resolve_right fun h ↦ hne₁ (by simp [h])
  have hB₁ : B₁ = ⊤ := (eq_bot_or_eq_top B₁).resolve_left fun h ↦
    hne₁ (Submodule.Quotient.subsingleton_iff.mp (subsingleton_subquotient_iff.mpr (h ▸ bot_le)))
  have hA₂ : A₂ = ⊥ := (eq_bot_or_eq_top A₂).resolve_right fun h ↦ hne₂ (by simp [h])
  have hB₂ : B₂ = ⊤ := (eq_bot_or_eq_top B₂).resolve_left fun h ↦
    hne₂ (Submodule.Quotient.subsingleton_iff.mp (subsingleton_subquotient_iff.mpr (h ▸ bot_le)))
  have eM : subquotient A₁ B₁ ≃ₗ[Rᵐᵒᵖ] subquotient A₂ B₂ := by
    subst hA₁ hB₁ hA₂ hB₂
    exact LinearEquiv.refl Rᵐᵒᵖ _
  rw [SimpleRightModuleClass.mk_eq_mk_iff]
  exact ⟨e₁.symm.trans (eM.trans e₂)⟩

/-- For any maximal right ideal $\mathfrak{m}$, $[R / \mathfrak{m}] \in
\mathcal{C}_R(R / \mathfrak{m})$. -/
theorem mk_mem_simpleSubquotientClasses_quotient (m : MaximalRightIdeal R) :
    SimpleRightModuleClass.mk m ∈ simpleSubquotientClasses R (R ⧸ m.1) :=
  ⟨⊥, ⊤, m, bot_le, rfl, ⟨(subquotientBotLeftEquiv ⊤).trans Submodule.topEquiv⟩⟩

/-- For any maximal right ideal $\mathfrak{m}$, $\mathcal{C}_R(R / \mathfrak{m}) =
\{[R / \mathfrak{m}]\}$. -/
theorem simpleSubquotientClasses_quotient_maximalRightIdeal (m : MaximalRightIdeal R) :
    simpleSubquotientClasses R (R ⧸ m.1) = {SimpleRightModuleClass.mk m} := by
  have : IsSimpleModule Rᵐᵒᵖ (R ⧸ m.1) := m.2
  exact (simpleSubquotientClasses_subsingleton_of_isSimpleModule (M := R ⧸ m.1)).eq_singleton_of_mem
    (mk_mem_simpleSubquotientClasses_quotient m)

/-- Every right $R$-module of finite length has finitely many simple subquotient classes. -/
theorem finite_simpleSubquotientClasses_of_isFiniteLength (h : IsFiniteLength Rᵐᵒᵖ M) :
    (simpleSubquotientClasses R M).Finite := by
  induction h with
  | @of_subsingleton M _ _ _ =>
    rw [simpleSubquotientClasses_eq_empty_of_subsingleton]
    exact Set.finite_empty
  | @of_simple_quotient M _ _ K _ _ ih =>
    rw [simpleSubquotientClasses_eq_union K]
    exact ih.union (simpleSubquotientClasses_subsingleton_of_isSimpleModule (M := M ⧸ K)).finite

end SubquotientAndFiniteSimpleClasses

section GabrielFilter

variable {R : Type*} [Ring R]

variable (R) in
/-- The Gabriel filter $\mathcal{F}_X$ of nonzero right ideals $I \le R_R$ such that
$\mathcal{C}_R(R / I)$ is disjoint from $X$. -/
def gabrielFilter (X : Set (SimpleRightModuleClass R)) : Set (Submodule Rᵐᵒᵖ R) :=
  {I : Submodule Rᵐᵒᵖ R | I ≠ ⊥ ∧ Disjoint (simpleSubquotientClasses R (R ⧸ I)) X}

variable (R) in
/-- Definitional unfolding of `gabrielFilter`. -/
theorem gabrielFilter_def (X : Set (SimpleRightModuleClass R)) :
    gabrielFilter R X =
      {I : Submodule Rᵐᵒᵖ R | I ≠ ⊥ ∧ Disjoint (simpleSubquotientClasses R (R ⧸ I)) X} := rfl

/-- Membership in `gabrielFilter R X` holds iff `I ≠ ⊥` and `R ⧸ I` avoids simple classes in `X`. -/
@[grind =]
theorem mem_gabrielFilter_iff {X : Set (SimpleRightModuleClass R)} {I : Submodule Rᵐᵒᵖ R} :
    I ∈ gabrielFilter R X ↔ I ≠ ⊥ ∧ Disjoint (simpleSubquotientClasses R (R ⧸ I)) X := Iff.rfl

/-- A nonzero maximal right ideal $\mathfrak{m}$ belongs to `gabrielFilter R X` iff
$[R / \mathfrak{m}] \notin X$. -/
theorem maximalRightIdeal_mem_gabrielFilter_iff {X : Set (SimpleRightModuleClass R)}
    (m : MaximalRightIdeal R) (hm : m.1 ≠ ⊥) :
    m.1 ∈ gabrielFilter R X ↔ SimpleRightModuleClass.mk m ∉ X := by
  rw [mem_gabrielFilter_iff, and_iff_right hm, simpleSubquotientClasses_quotient_maximalRightIdeal,
    Set.disjoint_singleton_left]

/-- In a nontrivial ring $R$, $\top \in \mathrm{gabrielFilter}\, R\, X$. -/
theorem top_mem_gabrielFilter [Nontrivial R] (X : Set (SimpleRightModuleClass R)) :
    (⊤ : Submodule Rᵐᵒᵖ R) ∈ gabrielFilter R X := by
  have : Subsingleton (R ⧸ (⊤ : Submodule Rᵐᵒᵖ R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  refine ⟨top_ne_bot, ?_⟩
  rw [simpleSubquotientClasses_eq_empty_of_subsingleton]
  exact Set.empty_disjoint X

/-- The zero right ideal $\bot$ never belongs to `gabrielFilter R X`. -/
theorem bot_notMem_gabrielFilter (X : Set (SimpleRightModuleClass R)) :
    (⊥ : Submodule Rᵐᵒᵖ R) ∉ gabrielFilter R X :=
  fun h ↦ h.1 rfl

/-- Upward closure of `gabrielFilter`. -/
theorem mem_gabrielFilter_of_le {X : Set (SimpleRightModuleClass R)} {I J : Submodule Rᵐᵒᵖ R}
    (hI : I ∈ gabrielFilter R X) (hle : I ≤ J) : J ∈ gabrielFilter R X :=
  ⟨ne_bot_of_le_ne_bot hI.1 hle,
    hI.2.mono_left (simpleSubquotientClasses_le_of_surjective (Submodule.factor hle)
      (Submodule.factor_surjective hle))⟩

/-- Binary intersection closure of `gabrielFilter` whenever $I_1 \sqcap I_2 \ne \bot$. -/
theorem inf_mem_gabrielFilter_of_ne_bot {X : Set (SimpleRightModuleClass R)}
    {I₁ I₂ : Submodule Rᵐᵒᵖ R} (h₁ : I₁ ∈ gabrielFilter R X) (h₂ : I₂ ∈ gabrielFilter R X)
    (hne : I₁ ⊓ I₂ ≠ ⊥) : I₁ ⊓ I₂ ∈ gabrielFilter R X :=
  ⟨hne, (h₁.2.union_left h₂.2).mono_left
    (simpleSubquotientClasses_quotient_subset_union_of_hom (I₁.mkQ.comp I₂.subtype)
      fun x hx ↦ ⟨(Submodule.Quotient.mk_eq_zero I₁).mp hx, x.2⟩)⟩

/-- Over a right Noetherian domain $R$, `gabrielFilter R X` is closed under binary intersections. -/
theorem inf_mem_gabrielFilter [IsDomain R] [IsNoetherian Rᵐᵒᵖ R]
    {X : Set (SimpleRightModuleClass R)} {I₁ I₂ : Submodule Rᵐᵒᵖ R}
    (h₁ : I₁ ∈ gabrielFilter R X) (h₂ : I₂ ∈ gabrielFilter R X) :
    I₁ ⊓ I₂ ∈ gabrielFilter R X := by
  refine inf_mem_gabrielFilter_of_ne_bot h₁ h₂ fun hbot ↦ ?_
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₁.1
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₂.1
  obtain ⟨r', s', hOre⟩ :=
    exists_right_ore_of_isRightNoetherianDomain r ⟨s, mem_nonZeroDivisors_of_ne_zero hs0⟩
  have hmem : r * (s' : R) ∈ I₁ ⊓ I₂ :=
    ⟨I₁.smul_mem (MulOpposite.op (s' : R)) hr, hOre.symm ▸ I₂.smul_mem (MulOpposite.op r') hs⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact mul_ne_zero hr0 (nonZeroDivisors.coe_ne_zero s') hmem

/-- Over a right Noetherian domain $R$, `gabrielFilter R X` is an order filter (`Order.IsPFilter`)
on the lattice of right ideals of $R$. -/
theorem isPFilter_gabrielFilter [IsDomain R] [IsNoetherian Rᵐᵒᵖ R]
    (X : Set (SimpleRightModuleClass R)) :
    Order.IsPFilter (gabrielFilter R X) :=
  Order.IsPFilter.of_def ⟨⊤, top_mem_gabrielFilter X⟩
    (fun I₁ h₁ I₂ h₂ ↦ ⟨I₁ ⊓ I₂, inf_mem_gabrielFilter h₁ h₂, inf_le_left, inf_le_right⟩)
    fun hle hI ↦ mem_gabrielFilter_of_le hI hle

variable (R) in
/-- `gabrielFilter R ∅` consists of all nonzero right ideals of $R$. -/
@[simp]
theorem gabrielFilter_empty : gabrielFilter R ∅ = {I : Submodule Rᵐᵒᵖ R | I ≠ ⊥} := by
  ext I; simp [mem_gabrielFilter_iff]

/-- `gabrielFilter R (X ∪ Y) = gabrielFilter R X ∩ gabrielFilter R Y`. -/
theorem gabrielFilter_union (X Y : Set (SimpleRightModuleClass R)) :
    gabrielFilter R (X ∪ Y) = gabrielFilter R X ∩ gabrielFilter R Y := by
  ext I
  simp only [Set.mem_inter_iff, mem_gabrielFilter_iff, Set.disjoint_union_right]
  tauto

/-- Antitonicity of `gabrielFilter`. -/
theorem gabrielFilter_anti : Antitone (gabrielFilter R) :=
  fun _ _ hYX _ ⟨hne, hdisj⟩ ↦ ⟨hne, hdisj.mono_right hYX⟩

/-- If $R$ is not a simple right $R$-module, every maximal right ideal of $R$ is nonzero. -/
theorem maximalRightIdeal_ne_bot_of_not_isSimpleModule (hns : ¬ IsSimpleModule Rᵐᵒᵖ R)
    (m : MaximalRightIdeal R) : m.1 ≠ ⊥ := fun hbot ↦ by
  have : IsSimpleModule Rᵐᵒᵖ (R ⧸ m.1) := m.2
  exact hns (IsSimpleModule.congr (Submodule.quotEquivOfEqBot m.1 hbot).symm)

/-- A ring satisfying `HasInfinitelyManySimpleRightModules R` is not a simple right $R$-module. -/
theorem not_isSimpleModule_of_hasInfinitelyManySimpleRightModules
    (hInf : HasInfinitelyManySimpleRightModules R) : ¬ IsSimpleModule Rᵐᵒᵖ R := fun _ ↦ by
  have : Infinite (SimpleRightModuleClass R) := hasInfinitelyManySimpleRightModules_iff.mp hInf
  have : Subsingleton (MaximalRightIdeal R) :=
    ⟨fun m₁ m₂ ↦ Subtype.ext <| by
      have hm₁ : m₁.1 = ⊥ :=
        (eq_bot_or_eq_top m₁.1).resolve_right (isSimpleModule_iff_isCoatom.mp m₁.2).1
      have hm₂ : m₂.1 = ⊥ :=
        (eq_bot_or_eq_top m₂.1).resolve_right (isSimpleModule_iff_isCoatom.mp m₂.2).1
      rw [hm₁, hm₂]⟩
  have : Subsingleton (SimpleRightModuleClass R) :=
    ⟨Quotient.ind₂ fun a b ↦ congr_arg _ (Subsingleton.elim a b)⟩
  exact not_subsingleton (SimpleRightModuleClass R) inferInstance

end GabrielFilter

section GabrielOverring

variable {R : Type*} [Ring R] [IsDomain R] [IsNoetherian Rᵐᵒᵖ R] [OreLocalization.OreSet R⁰]

variable (R) in
/-- The Gabriel overring $R_X = \{s \in Q(R) \mid I_R(s) \in \mathcal{F}_X\} \le Q(R)$ associated
to $X \subseteq \mathcal{S}(R)$. -/
noncomputable def gabrielOverring (X : Set (SimpleRightModuleClass R)) :
    Subring (GoldieQuotient R) where
  carrier := {s : GoldieQuotient R | conductorRightIdeal R s ∈ gabrielFilter R X}
  one_mem' := by
    rw [Set.mem_ofPred_eq, conductorRightIdeal_one]
    exact top_mem_gabrielFilter X
  zero_mem' := by
    rw [Set.mem_ofPred_eq, conductorRightIdeal_zero]
    exact top_mem_gabrielFilter X
  neg_mem' {s} hs := by
    have hneg : conductorRightIdeal R (-s) = conductorRightIdeal R s := by
      ext r
      rw [mem_conductorRightIdeal_iff, mem_conductorRightIdeal_iff, neg_mul]
      exact (GoldieQuotient.ringSubmodule R).neg_mem_iff
    rwa [Set.mem_ofPred_eq, hneg]
  add_mem' hs₁ hs₂ := by
    rw [Set.mem_ofPred_eq]
    refine mem_gabrielFilter_of_le (inf_mem_gabrielFilter hs₁ hs₂) fun r hr ↦ ?_
    rcases Submodule.mem_inf.mp hr with ⟨hr₁, hr₂⟩
    rw [mem_conductorRightIdeal_iff] at hr₁ hr₂ ⊢
    rw [add_mul]
    exact add_mem hr₁ hr₂
  mul_mem' {s₁ s₂} hs₁ hs₂ := by
    let I₁ := conductorRightIdeal R s₁
    let I₂ := conductorRightIdeal R s₂
    let J := conductorRightIdeal R (s₁ * s₂)
    refine ⟨conductorRightIdeal_ne_bot (s₁ * s₂), ?_⟩
    let e : R ≃ₗ[Rᵐᵒᵖ] GoldieQuotient.ringSubmodule R :=
      LinearEquiv.ofInjective (GoldieQuotient.rightLinearMap R)
        GoldieQuotient.numeratorRingHom_injective
    let ψ : I₂ →ₗ[Rᵐᵒᵖ] GoldieQuotient.ringSubmodule R :=
      ((GoldieQuotient.mulRightLinearMap R s₂).comp I₂.subtype).codRestrict
        (GoldieQuotient.ringSubmodule R) fun x ↦ x.2
    let φ : I₂ →ₗ[Rᵐᵒᵖ] R ⧸ I₁ := I₁.mkQ.comp (e.symm.toLinearMap.comp ψ)
    have hker : ∀ x : I₂, φ x = 0 → (x : R) ∈ J := fun x hx ↦ by
      have hc : e.symm (ψ x) ∈ I₁ := (Submodule.Quotient.mk_eq_zero I₁).mp hx
      rw [mem_conductorRightIdeal_iff] at hc
      have hec : OreLocalization.numeratorRingHom (e.symm (ψ x)) =
          s₂ * OreLocalization.numeratorRingHom (x : R) :=
        congr_arg Subtype.val (e.apply_symm_apply (ψ x))
      rwa [mem_conductorRightIdeal_iff, mul_assoc, ← hec]
    exact (hs₁.2.union_left hs₂.2).mono_left
      (simpleSubquotientClasses_quotient_subset_union_of_hom φ hker)

variable (R) in
/-- Carrier characterization of `gabrielOverring R X` inside `GoldieQuotient R`. -/
theorem gabrielOverring_def (X : Set (SimpleRightModuleClass R)) :
    (gabrielOverring R X : Set (GoldieQuotient R)) =
      {s : GoldieQuotient R | conductorRightIdeal R s ∈ gabrielFilter R X} := rfl

/-- Membership in `gabrielOverring R X` holds iff `conductorRightIdeal R s ∈ gabrielFilter R X`. -/
@[simp, grind =]
theorem mem_gabrielOverring_iff {X : Set (SimpleRightModuleClass R)} {s : GoldieQuotient R} :
    s ∈ gabrielOverring R X ↔ conductorRightIdeal R s ∈ gabrielFilter R X := Iff.rfl

/-- The canonical image `OreLocalization.numeratorRingHom` of $R$ in `GoldieQuotient R` lies in
`gabrielOverring R X`. -/
theorem range_numeratorRingHom_subset_gabrielOverring (X : Set (SimpleRightModuleClass R)) :
    Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆
      (gabrielOverring R X : Set (GoldieQuotient R)) := by
  rintro _ ⟨r, rfl⟩
  rw [SetLike.mem_coe, mem_gabrielOverring_iff, conductorRightIdeal_numeratorRingHom]
  exact top_mem_gabrielFilter X

/-- `GoldieQuotient.ringSubmodule R` is contained in `gabrielOverring R X`. -/
theorem ringSubmodule_subset_gabrielOverring (X : Set (SimpleRightModuleClass R)) :
    (GoldieQuotient.ringSubmodule R : Set (GoldieQuotient R)) ⊆
      (gabrielOverring R X : Set (GoldieQuotient R)) :=
  fun _ hq ↦ range_numeratorRingHom_subset_gabrielOverring X
    (GoldieQuotient.mem_ringSubmodule_iff.mp hq)

/-- Antitonicity of `gabrielOverring`. -/
theorem gabrielOverring_anti : Antitone (gabrielOverring R) :=
  fun _ _ hYX _ hs ↦ gabrielFilter_anti hYX hs

/-- `gabrielOverring R (X ∪ Y) = gabrielOverring R X ⊓ gabrielOverring R Y`. -/
theorem gabrielOverring_union (X Y : Set (SimpleRightModuleClass R)) :
    gabrielOverring R (X ∪ Y) = gabrielOverring R X ⊓ gabrielOverring R Y := by
  ext s
  simp only [Subring.mem_inf, mem_gabrielOverring_iff, gabrielFilter_union, Set.mem_inter_iff]

/-- $s \in \mathrm{gabrielOverring}\, R\, X$ iff some $I \in \mathcal{F}_X$ satisfies
$I \le I_R(s)$. -/
theorem mem_gabrielOverring_iff_exists {X : Set (SimpleRightModuleClass R)}
    {s : GoldieQuotient R} :
    s ∈ gabrielOverring R X ↔ ∃ I ∈ gabrielFilter R X, I ≤ conductorRightIdeal R s :=
  ⟨fun hs ↦ ⟨conductorRightIdeal R s, hs, le_rfl⟩,
    fun ⟨_, hI, hle⟩ ↦ mem_gabrielFilter_of_le hI hle⟩

variable (R) in
/-- At $X = \emptyset$, `gabrielOverring R ∅` is the full Goldie quotient ring $\top$. -/
@[simp]
theorem gabrielOverring_empty : gabrielOverring R ∅ = ⊤ := by
  ext s; simp [conductorRightIdeal_ne_bot s]

variable (R) in
/-- Underlying set of `gabrielOverring R Set.univ` equals the canonical image of $R$ in
`GoldieQuotient R`. -/
theorem coe_gabrielOverring_univ :
    (gabrielOverring R Set.univ : Set (GoldieQuotient R)) =
      Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) := by
  refine Set.Subset.antisymm (fun s hs ↦ ?_)
    (range_numeratorRingHom_subset_gabrielOverring Set.univ)
  rw [SetLike.mem_coe, mem_gabrielOverring_iff, mem_gabrielFilter_iff, Set.disjoint_univ,
    Set.eq_empty_iff_forall_notMem] at hs
  by_contra hs_not
  have hproper : conductorRightIdeal R s ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : R) ∈ conductorRightIdeal R s := htop ▸ Submodule.mem_top
    rw [mem_conductorRightIdeal_iff, map_one, mul_one, GoldieQuotient.mem_ringSubmodule_iff] at h1
    exact hs_not h1
  obtain ⟨M, ⟨hle, hM_ne⟩, hM_max⟩ :=
    wellFounded_gt.has_min {J : Submodule Rᵐᵒᵖ R | conductorRightIdeal R s ≤ J ∧ J ≠ ⊤}
      ⟨conductorRightIdeal R s, le_rfl, hproper⟩
  have hcoatom : IsCoatom M :=
    ⟨hM_ne, fun J hMJ ↦ by by_contra hJ_ne; exact hM_max J ⟨hle.trans hMJ.le, hJ_ne⟩ hMJ⟩
  let m : MaximalRightIdeal R := ⟨M, isSimpleModule_iff_isCoatom.mpr hcoatom⟩
  exact hs.2 (SimpleRightModuleClass.mk m)
    (simpleSubquotientClasses_le_of_surjective (Submodule.factor hle)
      (Submodule.factor_surjective hle) (mk_mem_simpleSubquotientClasses_quotient m))

variable (R) in
/-- At `Set.univ`, `gabrielOverring R Set.univ` equals the range subring of
`OreLocalization.numeratorRingHom`. -/
@[simp]
theorem gabrielOverring_univ :
    gabrielOverring R Set.univ = (OreLocalization.numeratorRingHom (R := R) (S := R⁰)).range :=
  SetLike.coe_injective (coe_gabrielOverring_univ R)

variable (R) in
/-- When `SimpleRightModuleClass R` is a subsingleton, every Gabriel overring equals either
`gabrielOverring R Set.univ` or $\top$. -/
theorem gabrielOverring_eq_univ_or_top [Subsingleton (SimpleRightModuleClass R)]
    (X : Set (SimpleRightModuleClass R)) :
    gabrielOverring R X = gabrielOverring R Set.univ ∨ gabrielOverring R X = ⊤ := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact Or.inr (gabrielOverring_empty R)
  · refine Or.inl (congr_arg (gabrielOverring R) ?_)
    ext x
    simpa only [Set.mem_univ, iff_true, Subsingleton.elim x c] using hc

variable (R) in
/-- When `SimpleRightModuleClass R` is a subsingleton, the carrier of `gabrielOverring R X` equals
either the canonical image of $R$ or $\top$. -/
theorem coe_gabrielOverring_eq_range_or_eq_top [Subsingleton (SimpleRightModuleClass R)]
    (X : Set (SimpleRightModuleClass R)) :
    (gabrielOverring R X : Set (GoldieQuotient R)) =
      Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ∨
    gabrielOverring R X = ⊤ := by
  rcases gabrielOverring_eq_univ_or_top R X with h | h
  · exact Or.inl (by rw [h, coe_gabrielOverring_univ])
  · exact Or.inr h

/-- **Goodearl's strict order-reversal theorem**: over a right hereditary, right Noetherian Ore
domain $R$ that is not a simple right $R$-module, $Y \subsetneq X \implies R_X < R_Y$. -/
theorem gabrielOverring_strictAnti (hHer : IsRightHereditaryRing R)
    (hns : ¬ IsSimpleModule Rᵐᵒᵖ R) {X Y : Set (SimpleRightModuleClass R)} (hYX : Y ⊂ X) :
    gabrielOverring R X < gabrielOverring R Y := by
  refine lt_of_le_not_ge (gabrielOverring_anti hYX.subset) fun hle ↦ ?_
  obtain ⟨c, hcX, hcY⟩ := Set.exists_of_ssubset hYX
  obtain ⟨m, rfl⟩ := Quotient.exists_rep c
  have hm_ne_bot : m.1 ≠ ⊥ := maximalRightIdeal_ne_bot_of_not_isSimpleModule hns m
  obtain ⟨q, _, hq_cond⟩ := exists_notMem_ring_conductorRightIdeal_eq hHer m hm_ne_bot
  have hqY : q ∈ gabrielOverring R Y := by
    rw [mem_gabrielOverring_iff, hq_cond, maximalRightIdeal_mem_gabrielFilter_iff m hm_ne_bot]
    exact hcY
  have hqX : q ∉ gabrielOverring R X := by
    rw [mem_gabrielOverring_iff, hq_cond, maximalRightIdeal_mem_gabrielFilter_iff m hm_ne_bot]
    exact not_not.mpr hcX
  exact hqX (hle hqY)

/-- Over a right hereditary, right Noetherian Ore domain $R$ that is not a simple right $R$-module,
the assignment $X \mapsto R_X$ (`gabrielOverring R`) is injective. -/
theorem gabrielOverring_injective (hHer : IsRightHereditaryRing R)
    (hns : ¬ IsSimpleModule Rᵐᵒᵖ R) : Function.Injective (gabrielOverring R) := by
  have hsub : ∀ {X Y : Set (SimpleRightModuleClass R)},
      gabrielOverring R X = gabrielOverring R Y → X ⊆ Y := fun {X Y} heq ↦ by
    by_contra hnot
    have hlt := gabrielOverring_strictAnti hHer hns
      ⟨Set.subset_union_right, fun h ↦ hnot (Set.subset_union_left.trans h)⟩
    rw [gabrielOverring_union, heq, inf_idem] at hlt
    exact lt_irrefl _ hlt
  exact fun _ _ heq ↦ Set.Subset.antisymm (hsub heq) (hsub heq.symm)

/-- When $R$ is a right hereditary, right Noetherian Ore domain satisfying
`HasInfinitelyManySimpleRightModules R`, the type of intermediate subrings between $\iota(R)$ and
`GoldieQuotient R` is infinite. -/
theorem infinite_intermediateSubring_of_hasInfinitelyManySimpleRightModules
    (hHer : IsRightHereditaryRing R) (hInf : HasInfinitelyManySimpleRightModules R) :
    Infinite {T : Subring (GoldieQuotient R) //
      Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T} := by
  have : Infinite (SimpleRightModuleClass R) := hasInfinitelyManySimpleRightModules_iff.mp hInf
  have hinj := gabrielOverring_injective hHer
    (not_isSimpleModule_of_hasInfinitelyManySimpleRightModules hInf)
  exact Infinite.of_injective
    (fun X ↦ ⟨gabrielOverring R X, range_numeratorRingHom_subset_gabrielOverring X⟩)
    fun _ _ h ↦ hinj (congr_arg Subtype.val h)

/-- When $R$ is a right hereditary, right Noetherian Ore domain satisfying
`HasInfinitelyManySimpleRightModules R`, the type of intermediate subrings between $\iota(R)$ and
`GoldieQuotient R` is uncountable (`¬ Countable`). -/
theorem not_countable_intermediateSubring_of_hasInfinitelyManySimpleRightModules
    (hHer : IsRightHereditaryRing R) (hInf : HasInfinitelyManySimpleRightModules R) :
    ¬ Countable {T : Subring (GoldieQuotient R) //
      Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T} := by
  have : Infinite (SimpleRightModuleClass R) := hasInfinitelyManySimpleRightModules_iff.mp hInf
  let e := Infinite.natEmbedding (SimpleRightModuleClass R)
  have hinj := gabrielOverring_injective hHer
    (not_isSimpleModule_of_hasInfinitelyManySimpleRightModules hInf)
  let Φ : Set ℕ → {T : Subring (GoldieQuotient R) //
      Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T} :=
    fun S ↦ ⟨gabrielOverring R (e '' S), range_numeratorRingHom_subset_gabrielOverring _⟩
  have hΦ : Function.Injective Φ := fun S₁ S₂ h ↦
    Set.image_injective.mpr e.injective (hinj (congr_arg Subtype.val h))
  intro hcnt
  have : Countable (Set ℕ) := Function.Injective.countable hΦ
  obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
  obtain ⟨n, hn⟩ := hg {k : ℕ | k ∉ g k}
  have hmem : n ∈ g n ↔ n ∉ g n := Set.ext_iff.mp hn n
  by_cases hng : n ∈ g n
  · exact hmem.mp hng hng
  · exact hng (hmem.mpr hng)

/-- Over a left and right Noetherian, right hereditary domain $R$ satisfying
`HasInfinitelyManySimpleRightModules R`, `GoldieQuotient R` is not generated as a ring by $\iota(R)$
and any finite subset $F \subseteq Q(R)$. -/
theorem top_ne_subringClosure_range_union_finset [IsNoetherianRing R]
    (hHer : IsRightHereditaryRing R) (hInf : HasInfinitelyManySimpleRightModules R)
    (F : Finset (GoldieQuotient R)) :
    Subring.closure
      (Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ∪
        (F : Set (GoldieQuotient R))) ≠ ⊤ := by
  let U : Set (SimpleRightModuleClass R) :=
    ⋃ f ∈ F, simpleSubquotientClasses R (R ⧸ conductorRightIdeal R f)
  have hU_fin : U.Finite := F.finite_toSet.biUnion fun f _ ↦
    finite_simpleSubquotientClasses_of_isFiniteLength
      (isFiniteLength_quotient_of_ne_bot hHer _ (conductorRightIdeal_ne_bot f))
  let X : Set (SimpleRightModuleClass R) := Set.univ \ U
  have : Infinite (SimpleRightModuleClass R) := hasInfinitelyManySimpleRightModules_iff.mp hInf
  obtain ⟨c₀, hc₀⟩ := (Set.infinite_univ.sdiff hU_fin : X.Infinite).nonempty
  have hlt : gabrielOverring R X < gabrielOverring R (X \ {c₀}) :=
    gabrielOverring_strictAnti hHer
      (not_isSimpleModule_of_hasInfinitelyManySimpleRightModules hInf)
      ⟨Set.sdiff_subset, fun h ↦ (h hc₀).2 rfl⟩
  have hle : Subring.closure
      (Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ∪
        (F : Set (GoldieQuotient R))) ≤ gabrielOverring R X :=
    Subring.closure_le.mpr (Set.union_subset (range_numeratorRingHom_subset_gabrielOverring X)
      fun f hf ↦ (mem_gabrielOverring_iff.trans mem_gabrielFilter_iff).mpr
        ⟨conductorRightIdeal_ne_bot f, Set.disjoint_left.mpr fun _ hc hX ↦
          hX.2 (Set.mem_biUnion (Finset.mem_coe.mp hf) hc)⟩)
  exact fun hEq ↦ not_lt_of_ge (le_top.trans (hEq ▸ hle)) hlt

/-- Over a left and right Noetherian, right hereditary $k$-algebra domain $R$ satisfying
`HasInfinitelyManySimpleRightModules R`, `GoldieQuotient R` is not generated as a $k$-algebra by
any finite subset $F \subseteq Q(R)$. -/
theorem not_fg_top_goldieQuotient {k : Type*} [CommRing k] [Algebra k R] [IsNoetherianRing R]
    (hHer : IsRightHereditaryRing R) (hInf : HasInfinitelyManySimpleRightModules R)
    (F : Finset (GoldieQuotient R)) :
    Algebra.adjoin k (F : Set (GoldieQuotient R)) ≠ ⊤ := fun hF ↦
  top_ne_subringClosure_range_union_finset hHer hInf F <| eq_top_iff.mpr fun q _ ↦ by
    have hq : q ∈ Algebra.adjoin k (F : Set (GoldieQuotient R)) := hF.symm ▸ Algebra.mem_top
    exact Algebra.adjoin_induction (fun _ hx ↦ Subring.subset_closure (Or.inr hx))
      (fun c ↦ Subring.subset_closure (Or.inl ⟨algebraMap k R c, rfl⟩))
      (fun _ _ _ _ ↦ add_mem) (fun _ _ _ _ ↦ mul_mem) hq

/-- In particular, `GoldieQuotient R` is not generated over `Subring.center R` by any finite subset
$F \subseteq Q(R)$. -/
theorem not_fg_adjoin_center_goldieQuotient [IsNoetherianRing R]
    (hHer : IsRightHereditaryRing R) (hInf : HasInfinitelyManySimpleRightModules R)
    (F : Finset (GoldieQuotient R)) :
    Algebra.adjoin (Subring.center R) (F : Set (GoldieQuotient R)) ≠ ⊤ :=
  not_fg_top_goldieQuotient hHer hInf F

/-- Over a left and right Noetherian, right hereditary $k$-algebra domain $R$ satisfying
`HasInfinitelyManySimpleRightModules R`, `(⊤ : Subalgebra k (GoldieQuotient R))` is not finitely
generated (`Subalgebra.FG`). -/
theorem not_fg_top_subalgebra_goldieQuotient {k : Type*} [CommRing k] [Algebra k R]
    [IsNoetherianRing R] (hHer : IsRightHereditaryRing R)
    (hInf : HasInfinitelyManySimpleRightModules R) :
    ¬ (⊤ : Subalgebra k (GoldieQuotient R)).FG :=
  fun ⟨F, hF⟩ ↦ not_fg_top_goldieQuotient hHer hInf F hF

/-- Over a left and right Noetherian, right hereditary $k$-algebra domain $R$ satisfying
`HasInfinitelyManySimpleRightModules R`, `GoldieQuotient R` is not of finite type
(`Algebra.FiniteType`) over $k$. -/
theorem not_finiteType_goldieQuotient {k : Type*} [CommRing k] [Algebra k R] [IsNoetherianRing R]
    (hHer : IsRightHereditaryRing R) (hInf : HasInfinitelyManySimpleRightModules R) :
    ¬ Algebra.FiniteType k (GoldieQuotient R) :=
  fun h ↦ not_fg_top_subalgebra_goldieQuotient hHer hInf h.out

/-- In particular, `GoldieQuotient R` is not of finite type (`Algebra.FiniteType`) over
`Subring.center R`. -/
theorem not_finiteType_center_goldieQuotient [IsNoetherianRing R]
    (hHer : IsRightHereditaryRing R) (hInf : HasInfinitelyManySimpleRightModules R) :
    ¬ Algebra.FiniteType (Subring.center R) (GoldieQuotient R) :=
  not_finiteType_goldieQuotient hHer hInf

end GabrielOverring

section IntWitnesses

/-- The ring of integers $\mathbb{Z}$ is not a simple right $\mathbb{Z}$-module. -/
theorem not_isSimpleModule_int_op : ¬ IsSimpleModule ℤᵐᵒᵖ ℤ := by
  intro hSimple
  let I : Submodule ℤᵐᵒᵖ ℤ := Submodule.span ℤᵐᵒᵖ {(2 : ℤ)}
  rcases eq_bot_or_eq_top I with hbot | htop
  · have h2 : (2 : ℤ) ∈ I := Submodule.mem_span_singleton_self 2
    rw [hbot, Submodule.mem_bot] at h2
    exact absurd h2 (by decide)
  · have h1 : (1 : ℤ) ∈ I := htop ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp h1 with ⟨c, hc⟩
    change 2 * c.unop = 1 at hc
    omega

/-- Concrete non-vacuity and strict-inclusion witness on $\mathbb{Z}$: both
`gabrielOverring ℤ Set.univ` and `gabrielOverring ℤ ∅` are nontrivial subrings of
`GoldieQuotient ℤ` satisfying `gabrielOverring ℤ Set.univ < gabrielOverring ℤ ∅`. -/
theorem gabrielOverring_int_univ_lt_empty :
    have : IsNoetherian ℤᵐᵒᵖ ℤ := isRightNoetherianRing_iff.mp isRightNoetherianRing_int
    Nontrivial ↥(gabrielOverring ℤ Set.univ) ∧
      gabrielOverring ℤ Set.univ < gabrielOverring ℤ ∅ := by
  have : IsNoetherian ℤᵐᵒᵖ ℤ := isRightNoetherianRing_iff.mp isRightNoetherianRing_int
  refine ⟨inferInstance, gabrielOverring_strictAnti isHNPRing_int.isRightHereditaryRing
    not_isSimpleModule_int_op ⟨Set.empty_subset _, fun h ↦ ?_⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : Ideal ℤ, p.IsMaximal := Ideal.exists_maximal ℤ
  have hp_coatom : IsCoatom p := Ideal.isMaximal_def.mp hp
  let m : MaximalRightIdeal ℤ :=
    ⟨{ carrier := p
       add_mem' := p.add_mem
       zero_mem' := p.zero_mem
       smul_mem' := fun c x hx ↦ by
         change x * c.unop ∈ p
         rw [mul_comm]
         exact p.smul_mem c.unop hx },
     isSimpleModule_iff_isCoatom.mpr
       ⟨fun htop ↦ hp_coatom.1 (Submodule.eq_top_iff'.mpr fun x ↦ by
          have h1 : (1 : ℤ) ∈ p := by
            have : (1 : ℤ) ∈ (⊤ : Submodule ℤᵐᵒᵖ ℤ) := Submodule.mem_top
            rwa [← htop] at this
          simpa using p.smul_mem x h1),
        fun J hJ ↦ by
          let J' : Ideal ℤ :=
            { carrier := J
              add_mem' := J.add_mem
              zero_mem' := J.zero_mem
              smul_mem' := fun c x hx ↦ by
                simpa [MulOpposite.smul_eq_mul_unop, mul_comm] using
                  J.smul_mem (MulOpposite.op c) hx }
          have htop : J' = ⊤ := hp_coatom.2 J' (SetLike.coe_ssubset_coe.mp hJ)
          ext x
          refine ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩
          change x ∈ J'
          rw [htop]
          exact Submodule.mem_top⟩⟩
  exact h (Set.mem_univ (SimpleRightModuleClass.mk m))

end IntWitnesses
