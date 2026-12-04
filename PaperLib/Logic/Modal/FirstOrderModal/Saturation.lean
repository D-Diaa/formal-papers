/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.FirstOrderModal.StandardTranslation
public import PaperLib.Logic.Modal.Saturation

/-!
# $\omega$-Saturation and Converse Bisimulation Invariance for $\mathsf{FOM}^1$

This module develops model-theoretic $\omega$-saturation and converse bisimulation invariance
(the Hennessy--Milner property for $\omega$-saturated and finite constant-domain Kripke and
$\mathsf{S5}$-structures) for the one-variable fragment $\mathsf{FOM}^1$ of first-order modal logic
under standard Lean axioms:

- **$\omega$-saturation for $\mathsf{FOM}^1$ structures (`KripkeStructure.IsOmegaSaturated`,
  `S5Structure.IsOmegaSaturated`)**: classical $\omega$-saturation of the two-sorted correspondence
  structure `M.toCorrStructure`, equivalence with $\aleph_0$-saturation
  (`isOmegaSaturated_iff_isLambdaSaturated_aleph0`), saturation of finite structures
  (`IsOmegaSaturated.of_finite`), transfer from correspondence structures
  (`isOmegaSaturated_ofCorrStructure`), cross-universe isomorphism invariance
  (`isOmegaSaturated_iff_of_equiv`), and universe-lifting invariance (`IsOmegaSaturated.ulift`).
- **Converse bisimulation invariance
  (`KripkeStructure.bisimilar_iff_formulaEquiv_of_isOmegaSaturated`)**:
  between any two $\omega$-saturated constant-domain Kripke structures `M₁` and `M₂` (over any
  signature $\sigma \subseteq P$ and arbitrary universes), pointed $\sigma$-formula equivalence
  `FormulaEquiv` coincides with $\sigma$-bisimilarity `Bisimilar`, with factorized
  $\mathsf{S5}$ and finite-structure corollaries
  (`S5Structure.s5Bisimilar_iff_formulaEquiv_of_isOmegaSaturated`,
  `KripkeStructure.bisimilar_iff_formulaEquiv_of_finite`,
  `S5Structure.s5Bisimilar_iff_formulaEquiv_of_finite`).
- **Infinite-branching counterexample without $\omega$-saturation**: lifting `InfBranchWorld` to a
  unit-domain Kripke structure `infBranchKripke` yields nontrivial pointed pairs that are
  $\sigma$-formula equivalent yet neither $\sigma$-bisimilar nor $\omega$-saturated
  (`KripkeStructure.exists_formulaEquiv_not_bisimilar`,
  `KripkeStructure.exists_nontrivial_not_isOmegaSaturated`).

## Main definitions

- `FirstOrderModal.KripkeStructure.IsOmegaSaturated`,
  `FirstOrderModal.S5Structure.IsOmegaSaturated`: $\omega$-saturation of constant-domain Kripke
  and $\mathsf{S5}$-structures via their two-sorted correspondence structures.
- `FirstOrderModal.Formula.toModal`: erasure of domain quantifiers from $\mathsf{FOM}^1$
  formulas to propositional modal formulas.
- `FirstOrderModal.KripkeStructure.infBranchKripke`: unit-domain constant-domain Kripke lift of
  `InfBranchWorld`.

## Main results

- `FirstOrderModal.KripkeStructure.isOmegaSaturated_iff_isLambdaSaturated_aleph0`,
  `FirstOrderModal.KripkeStructure.IsOmegaSaturated.of_finite`,
  `FirstOrderModal.KripkeStructure.isOmegaSaturated_ofCorrStructure`,
  `FirstOrderModal.KripkeStructure.isOmegaSaturated_iff_of_equiv`,
  `FirstOrderModal.KripkeStructure.IsOmegaSaturated.ulift`: characterizations and invariance of
  $\omega$-saturation (with `S5Structure` counterparts).
- `FirstOrderModal.KripkeStructure.bisimilar_iff_formulaEquiv_of_isOmegaSaturated`,
  `FirstOrderModal.S5Structure.s5Bisimilar_iff_formulaEquiv_of_isOmegaSaturated`,
  `FirstOrderModal.KripkeStructure.bisimilar_iff_formulaEquiv_of_finite`,
  `FirstOrderModal.S5Structure.s5Bisimilar_iff_formulaEquiv_of_finite`: Hennessy--Milner converse
  bisimulation theorems for $\omega$-saturated and finite structures.
- `FirstOrderModal.KripkeStructure.exists_formulaEquiv_not_bisimilar`,
  `FirstOrderModal.KripkeStructure.exists_nontrivial_isOmegaSaturated`,
  `FirstOrderModal.KripkeStructure.exists_nontrivial_not_isOmegaSaturated`: counterexample without
  $\omega$-saturation and positive/negative non-vacuity witnesses.

## References

- P. Blackburn, M. de Rijke, and Y. Venema, *Modal Logic*, Cambridge Tracts in Theoretical Computer
  Science, Vol. 53, Cambridge University Press, 2001, doi:10.1017/CBO9781107050884.
- D. M. Gabbay, A. Kurucz, F. Wolter, and M. Zakharyaschev, *Many-Dimensional Modal Logics: Theory
  and Applications*, Studies in Logic and the Foundations of Mathematics, Vol. 148, Elsevier, 2003,
  doi:10.1016/S0049-237X(03)X8001-5.
- W. Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997, ISBN 0-521-58713-1.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic, Cambridge University
  Press, 2012, doi:10.1017/CBO9781139015417.
-/

public section

namespace FirstOrderModal

open FirstOrder Cardinal

universe u v w w₁ w₂ w₃ w₄ v₁ v₂

section OmegaSaturation

/-- A constant-domain `KripkeStructure` is $\omega$-saturated when its two-sorted correspondence
structure `(M.W ⊕ M.D, M.toCorrStructure)` is $\omega$-saturated in `fomCorrLanguage P`. -/
def KripkeStructure.IsOmegaSaturated {P : Type u} (M : KripkeStructure.{u, w₁, w₂} P) : Prop :=
  @Language.IsOmegaSaturated (fomCorrLanguage P) (M.W ⊕ M.D) M.toCorrStructure

/-- Definitional expansion of `KripkeStructure.IsOmegaSaturated`. -/
lemma KripkeStructure.isOmegaSaturated_def {P : Type u} (M : KripkeStructure.{u, w₁, w₂} P) :
    M.IsOmegaSaturated =
      @Language.IsOmegaSaturated (fomCorrLanguage P) (M.W ⊕ M.D) M.toCorrStructure := by rfl

/-- Unfolding characterization of `KripkeStructure.IsOmegaSaturated`. -/
@[simp, grind =]
theorem KripkeStructure.isOmegaSaturated_iff {P : Type u}
    {M : KripkeStructure.{u, w₁, w₂} P} :
    M.IsOmegaSaturated ↔
      @Language.IsOmegaSaturated (fomCorrLanguage P) (M.W ⊕ M.D) M.toCorrStructure := by rfl

/-- An `S5Structure` is $\omega$-saturated when its underlying `KripkeStructure` is
$\omega$-saturated. -/
def S5Structure.IsOmegaSaturated {P : Type u} (M : S5Structure.{u, w₁, w₂} P) : Prop :=
  M.toKripkeStructure.IsOmegaSaturated

/-- Definitional expansion of `S5Structure.IsOmegaSaturated`. -/
lemma S5Structure.isOmegaSaturated_def {P : Type u} (M : S5Structure.{u, w₁, w₂} P) :
    M.IsOmegaSaturated = M.toKripkeStructure.IsOmegaSaturated := by rfl

/-- Unfolding characterization of `S5Structure.IsOmegaSaturated`. -/
@[simp, grind =]
theorem S5Structure.isOmegaSaturated_iff {P : Type u} {M : S5Structure.{u, w₁, w₂} P} :
    M.IsOmegaSaturated ↔ M.toKripkeStructure.IsOmegaSaturated := by rfl

/-- Equivalence between `KripkeStructure.IsOmegaSaturated` and $\aleph_0$-saturation of the
two-sorted correspondence structure `M.toCorrStructure`. -/
theorem KripkeStructure.isOmegaSaturated_iff_isLambdaSaturated_aleph0 {P : Type u}
    {M : KripkeStructure.{u, w₁, w₂} P} :
    M.IsOmegaSaturated ↔
      @Language.IsLambdaSaturated (fomCorrLanguage P) (M.W ⊕ M.D) M.toCorrStructure ℵ₀ :=
  @Language.isOmegaSaturated_iff_isLambdaSaturated_aleph0 (fomCorrLanguage P) (M.W ⊕ M.D)
    M.toCorrStructure

/-- Extract $\aleph_0$-saturation of `M.toCorrStructure` from `KripkeStructure.IsOmegaSaturated`. -/
theorem KripkeStructure.IsOmegaSaturated.isLambdaSaturated_aleph0 {P : Type u}
    {M : KripkeStructure.{u, w₁, w₂} P} (h : M.IsOmegaSaturated) :
    @Language.IsLambdaSaturated (fomCorrLanguage P) (M.W ⊕ M.D) M.toCorrStructure ℵ₀ :=
  KripkeStructure.isOmegaSaturated_iff_isLambdaSaturated_aleph0.mp h

/-- Equivalence between `S5Structure.IsOmegaSaturated` and $\aleph_0$-saturation of
`M.toKripkeStructure.toCorrStructure`. -/
theorem S5Structure.isOmegaSaturated_iff_isLambdaSaturated_aleph0 {P : Type u}
    {M : S5Structure.{u, w₁, w₂} P} :
    M.IsOmegaSaturated ↔
      @Language.IsLambdaSaturated (fomCorrLanguage P)
        (M.toKripkeStructure.W ⊕ M.toKripkeStructure.D) M.toKripkeStructure.toCorrStructure ℵ₀ :=
  KripkeStructure.isOmegaSaturated_iff_isLambdaSaturated_aleph0

/-- Every constant-domain `KripkeStructure` with finite world and domain carriers is
$\omega$-saturated. -/
theorem KripkeStructure.IsOmegaSaturated.of_finite {P : Type u}
    (M : KripkeStructure.{u, w₁, w₂} P) [Finite M.W] [Finite M.D] :
    M.IsOmegaSaturated :=
  @Language.IsOmegaSaturated.of_finite (fomCorrLanguage P) (M.W ⊕ M.D) M.toCorrStructure _

/-- Every `S5Structure` with finite world and domain carriers is $\omega$-saturated. -/
theorem S5Structure.IsOmegaSaturated.of_finite {P : Type u}
    (M : S5Structure.{u, w₁, w₂} P) [Finite M.W] [Finite M.D] :
    M.IsOmegaSaturated :=
  @KripkeStructure.IsOmegaSaturated.of_finite P M.toKripkeStructure ‹Finite M.W› ‹Finite M.D›

/-- An $\omega$-saturated `(fomCorrLanguage P)`-structure modeling `fomCorrTheory P` induces an
$\omega$-saturated reconstructed `KripkeStructure`. -/
theorem KripkeStructure.isOmegaSaturated_ofCorrStructure {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA_mod : A ⊨ fomCorrTheory P)
    (hA : (fomCorrLanguage P).IsOmegaSaturated A) :
    (KripkeStructure.ofCorrStructure A hA_mod).IsOmegaSaturated :=
  (@Language.Equiv.isOmegaSaturated_iff (fomCorrLanguage P) _ A
    (KripkeStructure.ofCorrStructure A hA_mod).toCorrStructure _
    (KripkeStructure.ofCorrStructureEquiv A hA_mod)).mpr hA

/-- An $\omega$-saturated `(fomCorrLanguage P)`-structure modeling `fomCorrTheory P` and
`fomS5Sentence P` induces an $\omega$-saturated reconstructed `S5Structure`. -/
theorem S5Structure.isOmegaSaturated_ofCorrStructure {P : Type u} (A : Type w)
    [(fomCorrLanguage P).Structure A] (hA_mod : A ⊨ fomCorrTheory P)
    (hs5 : A ⊨ fomS5Sentence P) (hA : (fomCorrLanguage P).IsOmegaSaturated A) :
    (S5Structure.ofCorrStructure A hA_mod hs5).IsOmegaSaturated := by
  rw [S5Structure.isOmegaSaturated_iff, S5Structure.toKripkeStructure_ofCorrStructure]
  exact KripkeStructure.isOmegaSaturated_ofCorrStructure A hA_mod hA

private lemma isLambdaSaturated_aleph0_of_equiv {L : Language.{u, v}}
    {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    (e : A ≃[L] B) (hA : L.IsLambdaSaturated A ℵ₀) :
    L.IsLambdaSaturated B ℵ₀ := by
  rw [Language.isLambdaSaturated_iff_forall_directed_one_type]
  intro I hI a p h_top h_inf h_sat
  -- Step 1: Reindex finite parameters `I` to `I₀ : Type w₁` and push `p` across `e.symm`.
  have hfin : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
  obtain ⟨n, ⟨g0⟩⟩ := Finite.exists_equiv_fin I
  let I₀ : Type w₁ := ULift.{w₁, 0} (Fin n)
  let g : I₀ ≃ I := Equiv.ulift.trans g0.symm
  have hI₀ : (#I₀ : Cardinal.{w₁}) < ℵ₀ := Cardinal.lt_aleph0_of_finite I₀
  let relab : L.Formula (I ⊕ Unit) → L.Formula (I₀ ⊕ Unit) :=
    Language.Formula.relabel (Sum.map g.symm id)
  let a₀ : I₀ → A := fun i ↦ e.symm (a (g i))
  let p₀ : Set (L.Formula (I₀ ⊕ Unit)) := relab '' p
  -- Step 2: Verify `p₀` is a directed finitely realized 1-type over `a₀` in `A`.
  have h_top₀ : ⊤ ∈ p₀ := ⟨⊤, h_top, rfl⟩
  have h_inf₀ : ∀ φ₀ ∈ p₀, ∀ ψ₀ ∈ p₀, φ₀ ⊓ ψ₀ ∈ p₀ := by
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩
    exact ⟨φ ⊓ ψ, h_inf φ hφ ψ hψ, rfl⟩
  have h_sat₀ : ∀ φ₀ ∈ p₀, ∃ x : A, φ₀.Realize (Sum.elim a₀ (fun _ : Unit ↦ x)) := by
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨y, hy⟩ := h_sat φ hφ
    refine ⟨e.symm y, ?_⟩
    have hmap := (e.symm.toElementaryEmbedding.map_formula φ
      (Sum.elim a (fun _ : Unit ↦ y))).mpr hy
    rw [Language.Formula.realize_relabel]
    have hfun : Sum.elim a₀ (fun _ : Unit ↦ e.symm y) ∘ Sum.map g.symm id =
        e.symm.toElementaryEmbedding ∘ Sum.elim a (fun _ : Unit ↦ y) := by
      ext (i | _)
      · simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl, Equiv.apply_symm_apply, a₀]
        rfl
      · rfl
    simpa only [hfun] using hmap
  -- Step 3: Realize `p₀` by `c : A` and transport `e c` back to `B`.
  obtain ⟨c, hc⟩ := hA.exists_realize_of_directed_one_type hI₀ a₀ p₀ h_top₀ h_inf₀ h_sat₀
  refine ⟨e c, fun φ hφ ↦ ?_⟩
  have hreal := hc (relab φ) ⟨φ, hφ, rfl⟩
  rw [Language.Formula.realize_relabel] at hreal
  have hfun : Sum.elim a₀ (fun _ : Unit ↦ c) ∘ Sum.map g.symm id =
      e.symm.toElementaryEmbedding ∘ Sum.elim a (fun _ : Unit ↦ e c) := by
    ext (i | _)
    · simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl, Equiv.apply_symm_apply, a₀]
      rfl
    · exact (e.symm_apply_apply c).symm
  rw [hfun] at hreal
  exact (e.symm.toElementaryEmbedding.map_formula φ
    (Sum.elim a (fun _ : Unit ↦ e c))).mp hreal

/-- Cross-universe isomorphism invariance of `KripkeStructure.IsOmegaSaturated`. -/
theorem KripkeStructure.isOmegaSaturated_iff_of_equiv {P : Type u}
    {M₁ : KripkeStructure.{u, w₁, w₂} P} {M₂ : KripkeStructure.{u, w₃, w₄} P}
    (e : let _ := M₁.toCorrStructure; let _ := M₂.toCorrStructure;
      (M₁.W ⊕ M₁.D) ≃[fomCorrLanguage P] (M₂.W ⊕ M₂.D)) :
    M₁.IsOmegaSaturated ↔ M₂.IsOmegaSaturated := by
  let _ := M₁.toCorrStructure
  let _ := M₂.toCorrStructure
  rw [KripkeStructure.isOmegaSaturated_iff_isLambdaSaturated_aleph0,
    KripkeStructure.isOmegaSaturated_iff_isLambdaSaturated_aleph0]
  exact ⟨fun h ↦ isLambdaSaturated_aleph0_of_equiv e h,
    fun h ↦ isLambdaSaturated_aleph0_of_equiv e.symm h⟩

/-- Cross-universe isomorphism invariance of `S5Structure.IsOmegaSaturated`. -/
theorem S5Structure.isOmegaSaturated_iff_of_equiv {P : Type u}
    {M₁ : S5Structure.{u, w₁, w₂} P} {M₂ : S5Structure.{u, w₃, w₄} P}
    (e : let _ := M₁.toKripkeStructure.toCorrStructure;
      let _ := M₂.toKripkeStructure.toCorrStructure;
      (M₁.toKripkeStructure.W ⊕ M₁.toKripkeStructure.D) ≃[fomCorrLanguage P]
        (M₂.toKripkeStructure.W ⊕ M₂.toKripkeStructure.D)) :
    M₁.IsOmegaSaturated ↔ M₂.IsOmegaSaturated :=
  KripkeStructure.isOmegaSaturated_iff_of_equiv e

private noncomputable def uliftCorrEquiv {P : Type u} (M : KripkeStructure.{u, w₁, w₂} P) :
    let _ := M.toCorrStructure
    let _ := (M.ulift.{v₁, v₂}).toCorrStructure
    (M.W ⊕ M.D) ≃[fomCorrLanguage P] ((M.ulift.{v₁, v₂}).W ⊕ (M.ulift.{v₁, v₂}).D) :=
  let _ := M.toCorrStructure
  let _ := (M.ulift.{v₁, v₂}).toCorrStructure
  { toFun := Sum.map ULift.up ULift.up
    invFun := Sum.map ULift.down ULift.down
    left_inv := fun x ↦ by cases x <;> rfl
    right_inv := fun x ↦ by cases x <;> rfl
    map_fun' := fun {n} f _ ↦ f.elim
    map_rel' := fun {n} r xs ↦ by
      match n, r with
      | 0, r => exact r.elim
      | 1, ULift.up false =>
        change @Language.Structure.RelMap (fomCorrLanguage P) _
            (M.ulift.{v₁, v₂}).toCorrStructure 1 (corrIsWorldRel P)
            (Sum.map ULift.up ULift.up ∘ xs) ↔
          @Language.Structure.RelMap (fomCorrLanguage P) _
            M.toCorrStructure 1 (corrIsWorldRel P) xs
        rw [KripkeStructure.toCorrStructure_relMap_isWorld (M := M.ulift.{v₁, v₂}),
          KripkeStructure.toCorrStructure_relMap_isWorld (M := M)]
        dsimp only [Function.comp_apply]
        cases hx : xs 0 with
        | inl w => exact ⟨fun _ ↦ ⟨w, rfl⟩, fun _ ↦ ⟨ULift.up w, rfl⟩⟩
        | inr d => exact ⟨fun ⟨_, hw⟩ ↦ (by cases hw), fun ⟨_, hw⟩ ↦ (by cases hw)⟩
      | 1, ULift.up true =>
        change @Language.Structure.RelMap (fomCorrLanguage P) _
            (M.ulift.{v₁, v₂}).toCorrStructure 1 (corrIsDomainRel P)
            (Sum.map ULift.up ULift.up ∘ xs) ↔
          @Language.Structure.RelMap (fomCorrLanguage P) _
            M.toCorrStructure 1 (corrIsDomainRel P) xs
        rw [KripkeStructure.toCorrStructure_relMap_isDomain (M := M.ulift.{v₁, v₂}),
          KripkeStructure.toCorrStructure_relMap_isDomain (M)]
        dsimp only [Function.comp_apply]
        cases hx : xs 0 with
        | inl w => exact ⟨fun ⟨_, hd⟩ ↦ (by cases hd), fun ⟨_, hd⟩ ↦ (by cases hd)⟩
        | inr d => exact ⟨fun _ ↦ ⟨d, rfl⟩, fun _ ↦ ⟨ULift.up d, rfl⟩⟩
      | 2, none =>
        change @Language.Structure.RelMap (fomCorrLanguage P) _
            (M.ulift.{v₁, v₂}).toCorrStructure 2 (corrAccRel P)
            (Sum.map ULift.up ULift.up ∘ xs) ↔
          @Language.Structure.RelMap (fomCorrLanguage P) _
            M.toCorrStructure 2 (corrAccRel P) xs
        rw [KripkeStructure.toCorrStructure_relMap_acc (M := M.ulift.{v₁, v₂}),
          KripkeStructure.toCorrStructure_relMap_acc (M := M)]
        dsimp only [Function.comp_apply]
        cases hx0 : xs 0 with
        | inl w₀ =>
          cases hx1 : xs 1 with
          | inl w₁ =>
            exact ⟨fun ⟨a, b, ha, hb, hab⟩ ↦ by
                cases Sum.inl.inj ha; cases Sum.inl.inj hb
                exact ⟨w₀, w₁, rfl, rfl,
                  (KripkeStructure.mem_ulift_rel.{v₁, v₂} M ⟨w₀⟩ ⟨w₁⟩).mp hab⟩,
              fun ⟨a, b, ha, hb, hab⟩ ↦ by
                cases Sum.inl.inj ha; cases Sum.inl.inj hb
                exact ⟨ULift.up w₀, ULift.up w₁, rfl, rfl,
                  (KripkeStructure.mem_ulift_rel.{v₁, v₂} M ⟨w₀⟩ ⟨w₁⟩).mpr hab⟩⟩
          | inr d₁ =>
            exact ⟨fun ⟨_, _, _, hb, _⟩ ↦ (by cases hb), fun ⟨_, _, _, hb, _⟩ ↦ (by cases hb)⟩
        | inr d₀ =>
          exact ⟨fun ⟨_, _, ha, _, _⟩ ↦ (by cases ha), fun ⟨_, _, ha, _, _⟩ ↦ (by cases ha)⟩
      | 2, some p =>
        change @Language.Structure.RelMap (fomCorrLanguage P) _
            (M.ulift.{v₁, v₂}).toCorrStructure 2 (corrSatRel p)
            (Sum.map ULift.up ULift.up ∘ xs) ↔
          @Language.Structure.RelMap (fomCorrLanguage P) _
            M.toCorrStructure 2 (corrSatRel p) xs
        rw [KripkeStructure.toCorrStructure_relMap_sat (M := M.ulift.{v₁, v₂}),
          KripkeStructure.toCorrStructure_relMap_sat (M := M)]
        dsimp only [Function.comp_apply]
        cases hx0 : xs 0 with
        | inl w₀ =>
          cases hx1 : xs 1 with
          | inl w₁ =>
            exact ⟨fun ⟨_, _, _, hb, _⟩ ↦ (by cases hb), fun ⟨_, _, _, hb, _⟩ ↦ (by cases hb)⟩
          | inr d₁ =>
            exact ⟨fun ⟨a, b, ha, hb, hab⟩ ↦ by
                cases Sum.inl.inj ha; cases Sum.inr.inj hb
                exact ⟨w₀, d₁, rfl, rfl,
                  (KripkeStructure.mem_ulift_interp.{v₁, v₂} M ⟨w₀⟩ p ⟨d₁⟩).mp hab⟩,
              fun ⟨a, b, ha, hb, hab⟩ ↦ by
                cases Sum.inl.inj ha; cases Sum.inr.inj hb
                exact ⟨ULift.up w₀, ULift.up d₁, rfl, rfl,
                  (KripkeStructure.mem_ulift_interp.{v₁, v₂} M ⟨w₀⟩ p ⟨d₁⟩).mpr hab⟩⟩
        | inr d₀ =>
          exact ⟨fun ⟨_, _, ha, _, _⟩ ↦ (by cases ha), fun ⟨_, _, ha, _, _⟩ ↦ (by cases ha)⟩
      | _ + 3, r => exact r.elim }

/-- Universe lifting preserves and reflects `KripkeStructure.IsOmegaSaturated`. -/
theorem KripkeStructure.isOmegaSaturated_ulift_iff {P : Type u}
    (M : KripkeStructure.{u, w₁, w₂} P) :
    (M.ulift.{v₁, v₂}).IsOmegaSaturated ↔ M.IsOmegaSaturated :=
  (KripkeStructure.isOmegaSaturated_iff_of_equiv (uliftCorrEquiv M)).symm

/-- Universe lifting preserves `KripkeStructure.IsOmegaSaturated`. -/
theorem KripkeStructure.IsOmegaSaturated.ulift {P : Type u}
    {M : KripkeStructure.{u, w₁, w₂} P} (h : M.IsOmegaSaturated) :
    (M.ulift.{v₁, v₂}).IsOmegaSaturated :=
  (KripkeStructure.isOmegaSaturated_ulift_iff M).mpr h

/-- Universe lifting preserves and reflects `S5Structure.IsOmegaSaturated`. -/
theorem S5Structure.isOmegaSaturated_ulift_iff {P : Type u}
    (M : S5Structure.{u, w₁, w₂} P) :
    (M.ulift.{v₁, v₂}).IsOmegaSaturated ↔ M.IsOmegaSaturated := by
  simpa only [S5Structure.isOmegaSaturated_iff, S5Structure.toKripkeStructure_ulift] using
    KripkeStructure.isOmegaSaturated_ulift_iff M.toKripkeStructure

/-- Universe lifting preserves `S5Structure.IsOmegaSaturated`. -/
theorem S5Structure.IsOmegaSaturated.ulift {P : Type u}
    {M : S5Structure.{u, w₁, w₂} P} (h : M.IsOmegaSaturated) :
    (M.ulift.{v₁, v₂}).IsOmegaSaturated :=
  (S5Structure.isOmegaSaturated_ulift_iff M).mpr h

end OmegaSaturation

section HennessyMilnerConverse

private lemma formulaEquiv_of_forall_imp {P : Type u} {σ : Set P}
    {M₁ : KripkeStructure.{u, w₁, w₂} P} {M₂ : KripkeStructure.{u, w₃, w₄} P}
    {w₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (hfwd : ∀ ψ : Formula P, ψ.sigSet ⊆ σ → M₁.Satisfies w₁ d₁ ψ → M₂.Satisfies w₂ d₂ ψ) :
    FormulaEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ := by
  refine formulaEquiv_iff.mpr fun φ hφ_sig ↦ ⟨hfwd φ hφ_sig, fun hφ₂ ↦ ?_⟩
  by_contra hnot
  exact hfwd φ.neg hφ_sig hnot hφ₂

private lemma exists_world_forth_of_isOmegaSaturated {P : Type u} {σ : Set P}
    {M₁ : KripkeStructure.{u, w₁, w₂} P} {M₂ : KripkeStructure.{u, w₃, w₄} P}
    (h₂ : M₂.IsOmegaSaturated) {w₁ v₁ : M₁.W} {d₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (heq : FormulaEquiv σ M₁ w₁ d₁ M₂ w₂ d₂) (hv₁ : (w₁, v₁) ∈ M₁.rel) :
    ∃ v₂ : M₂.W, (w₂, v₂) ∈ M₂.rel ∧ FormulaEquiv σ M₁ v₁ d₁ M₂ v₂ d₂ := by
  let _ := M₂.toCorrStructure
  -- Step 1: Form the directed 1-type `p` over `(w₂, d₂)` capturing the `M₁`-type of `(v₁, d₁)`.
  let I : Type (max w₃ w₄) := ULift.{max w₃ w₄, 0} (Fin 2)
  have hI : (#I : Cardinal.{max w₃ w₄}) < ℵ₀ := Cardinal.lt_aleph0_of_finite I
  let a : I → M₂.W ⊕ M₂.D := fun i ↦ match i.down with | 0 => Sum.inl w₂ | 1 => Sum.inr d₂
  let p : Set ((fomCorrLanguage P).Formula (I ⊕ Unit)) :=
    {θ | ∃ φ : Formula P, φ.sigSet ⊆ σ ∧ M₁.Satisfies v₁ d₁ φ ∧
      ∀ y : M₂.W, (w₂, y) ∈ M₂.rel → M₂.Satisfies y d₂ φ →
        θ.Realize (Sum.elim a (fun _ : Unit ↦ Sum.inl y))}
  have h_top : ⊤ ∈ p :=
    ⟨.top, Set.empty_subset σ, trivial, fun _ _ _ ↦ Language.Formula.realize_top.mpr trivial⟩
  have h_inf : ∀ θ₁ ∈ p, ∀ θ₂ ∈ p, θ₁ ⊓ θ₂ ∈ p := by
    rintro θ₁ ⟨φ₁, hs₁, hsat₁, h₁⟩ θ₂ ⟨φ₂, hs₂, hsat₂, h₂'⟩
    refine ⟨φ₁.and φ₂, Set.union_subset hs₁ hs₂, ⟨hsat₁, hsat₂⟩, fun y hy ⟨hy₁, hy₂⟩ ↦ ?_⟩
    exact Language.Formula.realize_inf.mpr ⟨h₁ y hy hy₁, h₂' y hy hy₂⟩
  have h_sat : ∀ θ ∈ p, ∃ x : M₂.W ⊕ M₂.D, θ.Realize (Sum.elim a (fun _ : Unit ↦ x)) := by
    rintro θ ⟨φ, hsig, hsatφ, hθ⟩
    have hdia₁ : M₁.Satisfies w₁ d₁ φ.dia := ⟨v₁, hv₁, hsatφ⟩
    obtain ⟨y, hy_rel, hy_sat⟩ := ((formulaEquiv_iff.mp heq) φ.dia hsig).mp hdia₁
    exact ⟨Sum.inl y, hθ y hy_rel hy_sat⟩
  -- Step 2: Realize `p` via `ℵ₀`-saturation and extract a world successor `v₂` of `w₂`.
  obtain ⟨c, hc⟩ :=
    h₂.isLambdaSaturated_aleph0.exists_realize_of_directed_one_type hI a p h_top h_inf h_sat
  have hworld : corrIsWorldFormula P (Sum.inr () : I ⊕ Unit) ∈ p := by
    refine ⟨.top, Set.empty_subset σ, trivial, fun y _ _ ↦ ?_⟩
    simp only [realize_corrIsWorldFormula, KripkeStructure.toCorrStructure_relMap_isWorld,
      Matrix.cons_val_zero, Sum.elim_inr]
    exact ⟨y, rfl⟩
  obtain ⟨v₂, hv₂_eq⟩ : ∃ v₂ : M₂.W, c = Sum.inl v₂ := by
    have h := hc _ hworld
    simpa only [realize_corrIsWorldFormula, KripkeStructure.toCorrStructure_relMap_isWorld,
      Matrix.cons_val_zero, Sum.elim_inr] using h
  subst hv₂_eq
  have hacc : corrAccFormula P (Sum.inl (ULift.up (0 : Fin 2))) (Sum.inr ()) ∈ p := by
    refine ⟨.top, Set.empty_subset σ, trivial, fun y hy _ ↦ ?_⟩
    simp only [realize_corrAccFormula, KripkeStructure.toCorrStructure_relMap_acc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Sum.elim_inl,
      Sum.elim_inr]
    exact ⟨w₂, y, rfl, rfl, hy⟩
  have hv₂_rel : (w₂, v₂) ∈ M₂.rel := by
    have h := hc _ hacc
    simp only [realize_corrAccFormula, KripkeStructure.toCorrStructure_relMap_acc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Sum.elim_inl,
      Sum.elim_inr] at h
    rcases h with ⟨u₁, u₂, hu₁, hu₂, hrel⟩
    cases Sum.inl.inj hu₁
    cases Sum.inl.inj hu₂
    exact hrel
  -- Step 3: Transfer all `σ`-formulas via `corrTranslation` to conclude `FormulaEquiv`.
  refine ⟨v₂, hv₂_rel, formulaEquiv_of_forall_imp fun ψ hψ_sig hψ₁ ↦ ?_⟩
  have hmem : ψ.corrTranslation (Sum.inr () : I ⊕ Unit) (Sum.inl (ULift.up 1)) ∈ p := by
    refine ⟨ψ, hψ_sig, hψ₁, fun y _ hy ↦ ?_⟩
    exact (realize_corrTranslation_toCorrStructure M₂ (Sum.inr ()) (Sum.inl (ULift.up 1))
      (Sum.elim a (fun _ : Unit ↦ Sum.inl y)) rfl rfl ψ).mpr hy
  exact (realize_corrTranslation_toCorrStructure M₂ (Sum.inr ()) (Sum.inl (ULift.up 1))
    (Sum.elim a (fun _ : Unit ↦ Sum.inl v₂)) rfl rfl ψ).mp (hc _ hmem)

private lemma exists_dom_forth_of_isOmegaSaturated {P : Type u} {σ : Set P}
    {M₁ : KripkeStructure.{u, w₁, w₂} P} {M₂ : KripkeStructure.{u, w₃, w₄} P}
    (h₂ : M₂.IsOmegaSaturated) {w₁ : M₁.W} {d₁ e₁ : M₁.D} {w₂ : M₂.W} {d₂ : M₂.D}
    (heq : FormulaEquiv σ M₁ w₁ d₁ M₂ w₂ d₂) :
    ∃ e₂ : M₂.D, FormulaEquiv σ M₁ w₁ e₁ M₂ w₂ e₂ := by
  let _ := M₂.toCorrStructure
  -- Step 1: Form the directed 1-type `p` over `w₂` capturing the `M₁`-type of `(w₁, e₁)`.
  let I : Type (max w₃ w₄) := ULift.{max w₃ w₄, 0} (Fin 1)
  have hI : (#I : Cardinal.{max w₃ w₄}) < ℵ₀ := Cardinal.lt_aleph0_of_finite I
  let a : I → M₂.W ⊕ M₂.D := fun _ ↦ Sum.inl w₂
  let p : Set ((fomCorrLanguage P).Formula (I ⊕ Unit)) :=
    {θ | ∃ φ : Formula P, φ.sigSet ⊆ σ ∧ M₁.Satisfies w₁ e₁ φ ∧
      ∀ e₂ : M₂.D, M₂.Satisfies w₂ e₂ φ →
        θ.Realize (Sum.elim a (fun _ : Unit ↦ Sum.inr e₂))}
  have h_top : ⊤ ∈ p :=
    ⟨.top, Set.empty_subset σ, trivial, fun _ _ ↦ Language.Formula.realize_top.mpr trivial⟩
  have h_inf : ∀ θ₁ ∈ p, ∀ θ₂ ∈ p, θ₁ ⊓ θ₂ ∈ p := by
    rintro θ₁ ⟨φ₁, hs₁, hsat₁, h₁⟩ θ₂ ⟨φ₂, hs₂, hsat₂, h₂'⟩
    refine ⟨φ₁.and φ₂, Set.union_subset hs₁ hs₂, ⟨hsat₁, hsat₂⟩, fun e₂ ⟨he₁, he₂⟩ ↦ ?_⟩
    exact Language.Formula.realize_inf.mpr ⟨h₁ e₂ he₁, h₂' e₂ he₂⟩
  have h_sat : ∀ θ ∈ p, ∃ x : M₂.W ⊕ M₂.D, θ.Realize (Sum.elim a (fun _ : Unit ↦ x)) := by
    rintro θ ⟨φ, hsig, hsatφ, hθ⟩
    have hex₁ : M₁.Satisfies w₁ d₁ φ.ex := ⟨e₁, hsatφ⟩
    obtain ⟨e₂, he₂⟩ := ((formulaEquiv_iff.mp heq) φ.ex hsig).mp hex₁
    exact ⟨Sum.inr e₂, hθ e₂ he₂⟩
  -- Step 2: Realize `p` via `ℵ₀`-saturation and extract a domain element `e₂ : M₂.D`.
  obtain ⟨c, hc⟩ :=
    h₂.isLambdaSaturated_aleph0.exists_realize_of_directed_one_type hI a p h_top h_inf h_sat
  have hdom : corrIsDomainFormula P (Sum.inr () : I ⊕ Unit) ∈ p := by
    refine ⟨.top, Set.empty_subset σ, trivial, fun e₂ _ ↦ ?_⟩
    simp only [realize_corrIsDomainFormula, KripkeStructure.toCorrStructure_relMap_isDomain,
      Matrix.cons_val_zero, Sum.elim_inr]
    exact ⟨e₂, rfl⟩
  obtain ⟨e₂, he₂_eq⟩ : ∃ e₂ : M₂.D, c = Sum.inr e₂ := by
    have h := hc _ hdom
    simpa only [realize_corrIsDomainFormula, KripkeStructure.toCorrStructure_relMap_isDomain,
      Matrix.cons_val_zero, Sum.elim_inr] using h
  subst he₂_eq
  -- Step 3: Transfer all `σ`-formulas via `corrTranslation` to conclude `FormulaEquiv`.
  refine ⟨e₂, formulaEquiv_of_forall_imp fun ψ hψ_sig hψ₁ ↦ ?_⟩
  have hmem : ψ.corrTranslation (Sum.inl (ULift.up 0 : I)) (Sum.inr ()) ∈ p := by
    refine ⟨ψ, hψ_sig, hψ₁, fun e' he' ↦ ?_⟩
    exact (realize_corrTranslation_toCorrStructure M₂ (Sum.inl (ULift.up 0)) (Sum.inr ())
      (Sum.elim a (fun _ : Unit ↦ Sum.inr e')) rfl rfl ψ).mpr he'
  exact (realize_corrTranslation_toCorrStructure M₂ (Sum.inl (ULift.up 0)) (Sum.inr ())
    (Sum.elim a (fun _ : Unit ↦ Sum.inr e₂)) rfl rfl ψ).mp (hc _ hmem)

/-- Between $\omega$-saturated constant-domain Kripke structures `M₁` and `M₂`, pointed
$\sigma$-formula equivalence `FormulaEquiv` forms a $\sigma$-bisimulation. -/
theorem KripkeStructure.isBisimulation_formulaEquiv_of_isOmegaSaturated {P : Type u} (σ : Set P)
    {M₁ : KripkeStructure.{u, w₁, w₂} P} {M₂ : KripkeStructure.{u, w₃, w₄} P}
    (h₁ : M₁.IsOmegaSaturated) (h₂ : M₂.IsOmegaSaturated) :
    IsBisimulation σ M₁ M₂ {p | FormulaEquiv σ M₁ p.1.1 p.1.2 M₂ p.2.1 p.2.2} := by
  rw [isBisimulation_iff]
  intro w₁ d₁ w₂ d₂ heq
  have heq' : FormulaEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ := heq
  refine ⟨fun p hp ↦ (formulaEquiv_iff.mp heq') (.atom p) (Set.singleton_subset_iff.mpr hp),
    fun v₁ hv₁ ↦ exists_world_forth_of_isOmegaSaturated h₂ heq' hv₁,
    fun v₂ hv₂ ↦ ?_,
    fun e₁ ↦ exists_dom_forth_of_isOmegaSaturated h₂ heq',
    fun e₂ ↦ ?_⟩
  · obtain ⟨v₁, hv₁, heq''⟩ := exists_world_forth_of_isOmegaSaturated h₁ heq'.symm hv₂
    exact ⟨v₁, hv₁, heq''.symm⟩
  · obtain ⟨e₁, heq''⟩ := exists_dom_forth_of_isOmegaSaturated h₁ heq'.symm
    exact ⟨e₁, heq''.symm⟩

/-- **Hennessy--Milner Theorem for $\omega$-Saturated $\mathsf{FOM}^1$-Structures**: between any
two $\omega$-saturated constant-domain Kripke structures `M₁` and `M₂`, pointed
$\sigma$-bisimilarity coincides with pointed $\sigma$-formula equivalence. -/
theorem KripkeStructure.bisimilar_iff_formulaEquiv_of_isOmegaSaturated {P : Type u} {σ : Set P}
    {M₁ : KripkeStructure.{u, w₁, w₂} P} {M₂ : KripkeStructure.{u, w₃, w₄} P}
    (h₁ : M₁.IsOmegaSaturated) (h₂ : M₂.IsOmegaSaturated)
    (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D) :
    Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ ↔ FormulaEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  ⟨Bisimilar.formulaEquiv, fun heq ↦ bisimilar_iff.mpr
    ⟨{p | FormulaEquiv σ M₁ p.1.1 p.1.2 M₂ p.2.1 p.2.2},
      KripkeStructure.isBisimulation_formulaEquiv_of_isOmegaSaturated σ h₁ h₂, heq⟩⟩

/-- **Hennessy--Milner Theorem for $\omega$-Saturated $\mathsf{S5}$-Structures**: between any two
$\omega$-saturated constant-domain $\mathsf{S5}$-structures `M₁` and `M₂`, pointed
$\sigma$-$\mathsf{S5}$-bisimilarity coincides with pointed $\sigma$-formula equivalence. -/
theorem S5Structure.s5Bisimilar_iff_formulaEquiv_of_isOmegaSaturated {P : Type u} {σ : Set P}
    {M₁ : S5Structure.{u, w₁, w₂} P} {M₂ : S5Structure.{u, w₃, w₄} P}
    (h₁ : M₁.IsOmegaSaturated) (h₂ : M₂.IsOmegaSaturated)
    (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D) :
    S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ ↔
      FormulaEquiv σ M₁.toKripkeStructure w₁ d₁ M₂.toKripkeStructure w₂ d₂ :=
  s5Bisimilar_iff_bisimilar.trans
    (KripkeStructure.bisimilar_iff_formulaEquiv_of_isOmegaSaturated h₁ h₂ w₁ d₁ w₂ d₂)

/-- **Finite Hennessy--Milner Theorem ($\mathsf{FOM}^1$ Kripke structures)**: between finite
constant-domain Kripke structures `M₁` and `M₂`, pointed $\sigma$-bisimilarity coincides with
pointed $\sigma$-formula equivalence. -/
theorem KripkeStructure.bisimilar_iff_formulaEquiv_of_finite {P : Type u} {σ : Set P}
    (M₁ : KripkeStructure.{u, w₁, w₂} P) (M₂ : KripkeStructure.{u, w₃, w₄} P)
    [Finite M₁.W] [Finite M₁.D] [Finite M₂.W] [Finite M₂.D]
    (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D) :
    Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ ↔ FormulaEquiv σ M₁ w₁ d₁ M₂ w₂ d₂ :=
  KripkeStructure.bisimilar_iff_formulaEquiv_of_isOmegaSaturated
    (KripkeStructure.IsOmegaSaturated.of_finite M₁)
    (KripkeStructure.IsOmegaSaturated.of_finite M₂) w₁ d₁ w₂ d₂

/-- **Finite Hennessy--Milner Theorem ($\mathsf{FOM}^1$ $\mathsf{S5}$-structures)**: between
finite constant-domain $\mathsf{S5}$-structures `M₁` and `M₂`, pointed
$\sigma$-$\mathsf{S5}$-bisimilarity coincides with pointed $\sigma$-formula equivalence. -/
theorem S5Structure.s5Bisimilar_iff_formulaEquiv_of_finite {P : Type u} {σ : Set P}
    (M₁ : S5Structure.{u, w₁, w₂} P) (M₂ : S5Structure.{u, w₃, w₄} P)
    [Finite M₁.W] [Finite M₁.D] [Finite M₂.W] [Finite M₂.D]
    (w₁ : M₁.W) (d₁ : M₁.D) (w₂ : M₂.W) (d₂ : M₂.D) :
    S5Bisimilar σ M₁ w₁ d₁ M₂ w₂ d₂ ↔
      FormulaEquiv σ M₁.toKripkeStructure w₁ d₁ M₂.toKripkeStructure w₂ d₂ :=
  S5Structure.s5Bisimilar_iff_formulaEquiv_of_isOmegaSaturated
    (S5Structure.IsOmegaSaturated.of_finite M₁)
    (S5Structure.IsOmegaSaturated.of_finite M₂) w₁ d₁ w₂ d₂

end HennessyMilnerConverse

section CounterexampleAndWitnesses

/-- Collapse a `FirstOrderModal.Formula P` to a propositional `ModalFormula P` by erasing domain
quantifiers (sound when `D = Unit`). -/
def Formula.toModal {P : Type u} : Formula P → ModalFormula P
  | .atom p => .var p
  | .top => .top
  | .neg φ => .neg φ.toModal
  | .and φ ψ => .and φ.toModal ψ.toModal
  | .ex φ => φ.toModal
  | .dia φ => .dia φ.toModal

/-- Definitional expansion of `Formula.toModal`. -/
lemma Formula.toModal_def {P : Type u} (φ : Formula P) :
    φ.toModal = match φ with
      | .atom p => .var p
      | .top => .top
      | .neg ψ => .neg ψ.toModal
      | .and ψ χ => .and ψ.toModal χ.toModal
      | .ex ψ => ψ.toModal
      | .dia ψ => .dia ψ.toModal := by
  cases φ <;> rfl

/-- Projection clause of `Formula.toModal` on `.atom`. -/
@[simp, grind =]
theorem Formula.toModal_atom {P : Type u} (p : P) :
    (Formula.atom p).toModal = ModalFormula.var p := by rfl

/-- Projection clause of `Formula.toModal` on `.top`. -/
@[simp, grind =]
theorem Formula.toModal_top {P : Type u} :
    (Formula.top : Formula P).toModal = ModalFormula.top := by rfl

/-- Projection clause of `Formula.toModal` on `.neg`. -/
@[simp, grind =]
theorem Formula.toModal_neg {P : Type u} (φ : Formula P) :
    φ.neg.toModal = φ.toModal.neg := by rfl

/-- Projection clause of `Formula.toModal` on `.and`. -/
@[simp, grind =]
theorem Formula.toModal_and {P : Type u} (φ ψ : Formula P) :
    (φ.and ψ).toModal = φ.toModal.and ψ.toModal := by rfl

/-- Projection clause of `Formula.toModal` on `.ex`. -/
@[simp, grind =]
theorem Formula.toModal_ex {P : Type u} (φ : Formula P) :
    φ.ex.toModal = φ.toModal := by rfl

/-- Projection clause of `Formula.toModal` on `.dia`. -/
@[simp, grind =]
theorem Formula.toModal_dia {P : Type u} (φ : Formula P) :
    φ.dia.toModal = φ.toModal.dia := by rfl

/-- Over a singleton domain `Unit`, `Formula.Satisfies` coincides with propositional
`ModalFormula.Satisfies` of `φ.toModal`. -/
@[simp]
theorem Formula.satisfies_unit_iff_toModal {P : Type u} {W : Type w}
    (R : SetRel W W) (I : W → P → Set Unit) (w : W) (φ : Formula P) :
    φ.Satisfies R I w () ↔ φ.toModal.Satisfies R (fun p ↦ {w' : W | () ∈ I w' p}) w := by
  induction φ generalizing w with
  | atom _ => rfl
  | top => rfl
  | neg _ ih => exact not_congr (ih w)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ w) (ih₂ w)
  | ex ψ ih =>
    simp only [Formula.satisfies_ex, Formula.toModal_ex]
    exact ⟨fun ⟨(), h⟩ ↦ (ih w).mp h, fun h ↦ ⟨(), (ih w).mpr h⟩⟩
  | dia _ ih =>
    simp only [Formula.satisfies_dia, Formula.toModal_dia, ModalFormula.satisfies_dia]
    exact exists_congr fun w' ↦ and_congr_right fun _ ↦ ih w'

/-- Constant-domain Kripke structure on `InfBranchWorld` with singleton domain `Unit` and empty
predicate interpretations, lifting the infinite-branching modal counterexample to $\mathsf{FOM}^1$.
-/
@[expose] def KripkeStructure.infBranchKripke (P : Type u) : KripkeStructure.{u, 0, 0} P where
  W := InfBranchWorld
  D := Unit
  nonemptyW := ⟨InfBranchWorld.leftRoot⟩
  nonemptyD := ⟨()⟩
  rel := InfBranchWorld.rel
  interp := fun _ _ ↦ ∅

/-- Definitional expansion of `KripkeStructure.infBranchKripke`. -/
lemma KripkeStructure.infBranchKripke_def (P : Type u) :
    KripkeStructure.infBranchKripke P =
      { W := InfBranchWorld
        D := Unit
        nonemptyW := ⟨InfBranchWorld.leftRoot⟩
        nonemptyD := ⟨()⟩
        rel := InfBranchWorld.rel
        interp := fun _ _ ↦ ∅ } := rfl

/-- World carrier of `KripkeStructure.infBranchKripke`. -/
@[simp]
theorem KripkeStructure.infBranchKripke_W (P : Type u) :
    (KripkeStructure.infBranchKripke P).W = InfBranchWorld := rfl

/-- Domain carrier of `KripkeStructure.infBranchKripke`. -/
@[simp]
theorem KripkeStructure.infBranchKripke_D (P : Type u) :
    (KripkeStructure.infBranchKripke P).D = Unit := rfl

/-- Accessibility relation of `KripkeStructure.infBranchKripke`. -/
@[simp]
theorem KripkeStructure.infBranchKripke_rel (P : Type u) :
    (KripkeStructure.infBranchKripke P).rel = InfBranchWorld.rel := rfl

/-- In `KripkeStructure.infBranchKripke P`, `leftRoot` and `rightRoot` are $\sigma$-formula
equivalent for every signature $\sigma \subseteq P$. -/
theorem KripkeStructure.infBranchKripke_formulaEquiv (P : Type u) (σ : Set P) :
    FormulaEquiv σ (KripkeStructure.infBranchKripke P) InfBranchWorld.leftRoot ()
      (KripkeStructure.infBranchKripke P) InfBranchWorld.rightRoot () := by
  refine formulaEquiv_iff.mpr fun φ _ ↦ ?_
  change φ.Satisfies InfBranchWorld.rel (fun _ _ ↦ ∅) InfBranchWorld.leftRoot () ↔
    φ.Satisfies InfBranchWorld.rel (fun _ _ ↦ ∅) InfBranchWorld.rightRoot ()
  rw [Formula.satisfies_unit_iff_toModal, Formula.satisfies_unit_iff_toModal]
  exact (ModalFormula.modalEquiv_iff.mp (InfBranchWorld.modalEquiv_leftRoot_rightRoot P))
    φ.toModal

/-- In `KripkeStructure.infBranchKripke P`, `leftRoot` and `rightRoot` are not $\sigma$-bisimilar
for any signature $\sigma \subseteq P$. -/
theorem KripkeStructure.infBranchKripke_not_bisimilar (P : Type u) (σ : Set P) :
    ¬ Bisimilar σ (KripkeStructure.infBranchKripke P) InfBranchWorld.leftRoot ()
      (KripkeStructure.infBranchKripke P) InfBranchWorld.rightRoot () := by
  intro h
  obtain ⟨B, hB, hmem⟩ := bisimilar_iff.mp h
  let B₀ : SetRel InfBranchWorld InfBranchWorld :=
    {p | ((p.1, ()), (p.2, ())) ∈ B}
  apply InfBranchWorld.not_bisimilar_leftRoot_rightRoot P
  refine SetRel.bisimilar_iff.mpr ⟨B₀, SetRel.isBisimulation_iff.mpr ?_, hmem⟩
  intro w₁ w₂ hw
  exact ⟨fun _ ↦ Iff.rfl,
    fun v₁ hv₁ ↦ hB.world_forth hw hv₁,
    fun v₂ hv₂ ↦ hB.world_back hw hv₂⟩

/-- Converse bisimulation invariance fails without $\omega$-saturation: for any predicate-symbol
type $P$ and signature $\sigma \subseteq P$, there exist a nontrivial `KripkeStructure` and two
$\sigma$-formula-equivalent pointed pairs that are not $\sigma$-bisimilar. -/
theorem KripkeStructure.exists_formulaEquiv_not_bisimilar (P : Type u) (σ : Set P) :
    ∃ (M : KripkeStructure.{u, 0, 0} P) (_ : Nontrivial M.W)
      (w₁ w₂ : M.W) (d : M.D),
      FormulaEquiv σ M w₁ d M w₂ d ∧ ¬ Bisimilar σ M w₁ d M w₂ d :=
  ⟨KripkeStructure.infBranchKripke P, InfBranchWorld.instNontrivial,
    InfBranchWorld.leftRoot, InfBranchWorld.rightRoot, (),
    KripkeStructure.infBranchKripke_formulaEquiv P σ,
    KripkeStructure.infBranchKripke_not_bisimilar P σ⟩

/-- Non-vacuity witness: there exists a nontrivial $\omega$-saturated constant-domain Kripke
structure over `ℕ` with nontrivial worlds, nontrivial domain, and nonempty accessibility
relation. -/
theorem KripkeStructure.exists_nontrivial_isOmegaSaturated :
    ∃ (M : KripkeStructure.{0, 0, 0} ℕ) (_ : Nontrivial M.W) (_ : Nontrivial M.D)
      (_ : M.rel.Nonempty), M.IsOmegaSaturated := by
  let M : KripkeStructure.{0, 0, 0} ℕ :=
    { W := Bool
      D := Bool
      nonemptyW := ⟨false⟩
      nonemptyD := ⟨false⟩
      rel := {p | p.1 = false ∧ p.2 = true}
      interp := fun w p ↦ if w = true ∧ p = 0 then {true} else ∅ }
  exact ⟨M, inferInstance, inferInstance, ⟨(false, true), rfl, rfl⟩,
    KripkeStructure.IsOmegaSaturated.of_finite M⟩

/-- Non-tautology witness: `KripkeStructure.infBranchKripke P` is a nontrivial Kripke structure that
is not $\omega$-saturated. -/
theorem KripkeStructure.exists_nontrivial_not_isOmegaSaturated (P : Type u) :
    ∃ (M : KripkeStructure.{u, 0, 0} P) (_ : Nontrivial M.W), ¬ M.IsOmegaSaturated :=
  ⟨KripkeStructure.infBranchKripke P, InfBranchWorld.instNontrivial, fun hsat ↦
    KripkeStructure.infBranchKripke_not_bisimilar P ∅
      ((KripkeStructure.bisimilar_iff_formulaEquiv_of_isOmegaSaturated hsat hsat
        InfBranchWorld.leftRoot () InfBranchWorld.rightRoot ()).mpr
        (KripkeStructure.infBranchKripke_formulaEquiv P ∅))⟩

end CounterexampleAndWitnesses

end FirstOrderModal
