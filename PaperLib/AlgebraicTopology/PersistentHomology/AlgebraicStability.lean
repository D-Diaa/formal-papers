module

public import PaperLib.AlgebraicTopology.PersistentHomology.InterleavingInterpolation

import PaperLib.AlgebraicTopology.PersistentHomology.BoundedInterleaving.Erosion

/-!
# Algebraic Stability Theorem for Bounded-Below Tame Persistence Modules

This module gives a self-contained proof, under standard Lean axioms, of the Algebraic Stability
Theorem (`CategoryTheory.algebraicStability_tameBarcode_le_realInterleavingDist`) for
bounded-below finite-type one-parameter persistence modules `M, N : ℝ ⥤ ModuleCat.{u} K` over an
arbitrary field `K`:
\[
  d_B(\mathrm{dgm}(M), \mathrm{dgm}(N)) \le d_I(M, N).
\]

Following Chazal, de Silva, Glisse, and Oudot (2016, Section 4.2), the proof combines four
ingredients:

1. **Off-critical rectangle counts (`AlgebraicTopology.ExtendedPersistenceDiagram.rectCount`)**:
   inclusion-exclusion expresses finite-bar counts in half-open rectangles `(a, b] × (c, d]` in
   terms of the off-critical persistent Betti numbers.
2. **Box Lemma**: for any `ε`-interleaving between pointwise finite-dimensional modules,
   rank-nullity and the interleaving triangle identity give `rectCount` monotonicity under
   `ε`-thickening when `b + 2ε ≤ c`.
3. **Essential-bar and local gap matching**: arbitrary `ε`-interleavings induce an `ε`-shift
   bijection on essential births
   (`extendedBottleneckDist_tameBarcode_le_of_interleaving_essential`), and when `4ε` is strictly
   smaller than every finite-bar persistence and every distinct finite-bar separation of
   `tameBarcode F`, the Box Lemma yields a partial planar `ε`-matching
   (`extendedBottleneckDist_tameBarcode_le_of_gap`).
4. **Interpolation connectedness**: chaining local steps along `interleavingInterpolation` on
   `[0, δ]` yields `extendedBottleneckDist (tameBarcode M) (tameBarcode N) ≤ (δ : ℝ≥0∞)` for any
   `δ`-interleaving, and hence `extendedBottleneckDist ≤ realInterleavingDist`.

## Main declarations

- `AlgebraicTopology.ExtendedPersistenceDiagram.rectCount`
- `AlgebraicTopology.ExtendedPersistenceDiagram.rectCount_def`
- `AlgebraicTopology.ExtendedPersistenceDiagram.persistentCount_add_eq`
- `CategoryTheory.extendedBottleneckDist_tameBarcode_le_of_interleaving_essential`
- `CategoryTheory.extendedBottleneckDist_tameBarcode_le_of_gap`
- `CategoryTheory.algebraicStability_tameBarcode_le_realInterleavingDist`

## Formalization notes

None.
-/

public section

open scoped ENNReal NNReal
open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

universe u

namespace AlgebraicTopology

/-- Number of finite bars `(x, y)` in `D.finitePoints` lying in the half-open rectangle
`(a, b] × (c, d]`, i.e. satisfying `a < x ≤ b` and `c < y ≤ d`. -/
noncomputable def ExtendedPersistenceDiagram.rectCount (D : ExtendedPersistenceDiagram)
    (a b c d : ℝ) : ℕ := by
  classical
  exact (D.finitePoints.filter fun p ↦ a < p.1 ∧ p.1 ≤ b ∧ c < p.2 ∧ p.2 ≤ d).card

/-- Definitional unfolding of `AlgebraicTopology.ExtendedPersistenceDiagram.rectCount`. -/
theorem ExtendedPersistenceDiagram.rectCount_def (D : ExtendedPersistenceDiagram) (a b c d : ℝ)
    [DecidablePred fun p : ℝ × ℝ ↦ a < p.1 ∧ p.1 ≤ b ∧ c < p.2 ∧ p.2 ≤ d] :
    D.rectCount a b c d =
      (D.finitePoints.filter fun p ↦ a < p.1 ∧ p.1 ≤ b ∧ c < p.2 ∧ p.2 ≤ d).card := by
  rw [ExtendedPersistenceDiagram.rectCount]
  exact congrArg (fun inst : DecidablePred (fun p : ℝ × ℝ ↦
      a < p.1 ∧ p.1 ≤ b ∧ c < p.2 ∧ p.2 ≤ d) ↦
    (@Multiset.filter _ _ inst D.finitePoints).card) (Subsingleton.elim _ _)

private lemma card_filter_eq_sum_ite_as {α : Type*} (m : Multiset α) (P : α → Prop)
    [DecidablePred P] :
    (m.filter P).card = (m.map fun x ↦ if P x then (1 : ℕ) else 0).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.filter_cons, Multiset.map_cons, Multiset.sum_cons]
    split_ifs <;> simp [ih, Nat.add_comm]

private lemma sum_map_add_as {α : Type*} (m : Multiset α) (f g : α → ℕ) :
    (m.map f).sum + (m.map g).sum = (m.map fun x ↦ f x + g x).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, ← ih]
    omega

private lemma sum_map_eq_zero_of_forall {α : Type*} (m : Multiset α) (f : α → ℕ)
    (hf : ∀ x ∈ m, f x = 0) : (m.map f).sum = 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, hf a (Multiset.mem_cons_self _ _),
      ih fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx)]

/-- Inclusion-exclusion identity relating `persistentCount` and `rectCount` for `a ≤ b` and
`c ≤ d`. -/
theorem ExtendedPersistenceDiagram.persistentCount_add_eq (D : ExtendedPersistenceDiagram)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    D.persistentCount b c + D.persistentCount a d =
      D.persistentCount a c + D.persistentCount b d + D.rectCount a b c d := by
  classical
  rw [D.persistentCount_def, D.persistentCount_def, D.persistentCount_def, D.persistentCount_def,
    D.rectCount_def]
  rw [← D.points_eq_map_finitePoints_add_map_essentialBirths]
  simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_map, Multiset.card_map]
  simp only [card_filter_eq_sum_ite_as, Function.comp_def, WithTop.coe_lt_coe,
    WithTop.coe_lt_top, and_true]
  have hess :
      (D.essentialBirths.map fun x : ℝ ↦ if x ≤ b then 1 else 0).sum +
        (D.essentialBirths.map fun x : ℝ ↦ if x ≤ a then 1 else 0).sum =
      (D.essentialBirths.map fun x : ℝ ↦ if x ≤ a then 1 else 0).sum +
        (D.essentialBirths.map fun x : ℝ ↦ if x ≤ b then 1 else 0).sum := Nat.add_comm _ _
  have hfin :
      (D.finitePoints.map fun p ↦ if p.1 ≤ b ∧ c < p.2 then 1 else 0).sum +
        (D.finitePoints.map fun p ↦ if p.1 ≤ a ∧ d < p.2 then 1 else 0).sum =
      (D.finitePoints.map fun p ↦ if p.1 ≤ a ∧ c < p.2 then 1 else 0).sum +
        (D.finitePoints.map fun p ↦ if p.1 ≤ b ∧ d < p.2 then 1 else 0).sum +
        (D.finitePoints.map fun p ↦
          if a < p.1 ∧ p.1 ≤ b ∧ c < p.2 ∧ p.2 ≤ d then 1 else 0).sum := by
    rw [sum_map_add_as, sum_map_add_as, sum_map_add_as]
    congr 1
    refine Multiset.map_congr rfl fun p _ ↦ ?_
    by_cases hxa : p.1 ≤ a <;> by_cases hxb : p.1 ≤ b <;>
      by_cases hyc : c < p.2 <;> by_cases hyd : d < p.2 <;>
      simp [hxa, hxb, hyc, hyd] <;> linarith
  omega

private lemma multiset_card_filter_le_of_imp {α : Type*} (m : Multiset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ x ∈ m, P x → Q x) :
    (m.filter P).card ≤ (m.filter Q).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.filter_cons, Multiset.filter_cons]
    have hs := ih fun x hx hpx ↦ hPQ x (Multiset.mem_cons_of_mem hx) hpx
    split_ifs with h1 h2
    · simp only [Multiset.card_add, Multiset.card_singleton]; omega
    · exact absurd (hPQ a (Multiset.mem_cons_self _ _) h1) h2
    · simp only [Multiset.card_add, Multiset.card_singleton, zero_add]; omega
    · simp only [zero_add, hs]

private lemma ExtendedPersistenceDiagram.rectCount_le_card_filter
    (D : ExtendedPersistenceDiagram) {a b c d : ℝ}
    (P : ℝ × ℝ → Prop) [DecidablePred P]
    (hP : ∀ p ∈ D.finitePoints, a < p.1 ∧ p.1 ≤ b ∧ c < p.2 ∧ p.2 ≤ d → P p) :
    D.rectCount a b c d ≤ (D.finitePoints.filter P).card := by
  classical
  rw [D.rectCount_def]
  exact multiset_card_filter_le_of_imp D.finitePoints _ P hP

private lemma ExtendedPersistenceDiagram.card_filter_le_rectCount
    (D : ExtendedPersistenceDiagram) {a b c d : ℝ}
    (P : ℝ × ℝ → Prop) [DecidablePred P]
    (hP : ∀ p ∈ D.finitePoints, P p → a < p.1 ∧ p.1 ≤ b ∧ c < p.2 ∧ p.2 ≤ d) :
    (D.finitePoints.filter P).card ≤ D.rectCount a b c d := by
  classical
  rw [D.rectCount_def]
  exact multiset_card_filter_le_of_imp D.finitePoints P _ hP

end AlgebraicTopology

namespace CategoryTheory

section BoxLemma

variable {K : Type u} [Field K]

private noncomputable def rectSubmodule (F : ℝ ⥤ ModuleCat.{u} K) {x c d : ℝ}
    (hxc : x ≤ c) (hcd : c ≤ d) : Submodule K (F.obj c) :=
  persistentSubmodule F hxc ⊓ LinearMap.ker (F.map (homOfLE hcd)).hom

private lemma finrank_rectSubmodule_add (F : ℝ ⥤ ModuleCat.{u} K) {x c d : ℝ}
    [FiniteDimensional K (F.obj c)]
    (hxc : x ≤ c) (hcd : c ≤ d) :
    persistentBetti F (hxc.trans hcd) + Module.finrank K (rectSubmodule F hxc hcd) =
      persistentBetti F hxc := by
  let P := persistentSubmodule F hxc
  let f : F.obj c →ₗ[K] F.obj d := (F.map (homOfLE hcd)).hom
  let g := f.domRestrict P
  have hker : LinearMap.ker g ≃ₗ[K] rectSubmodule F hxc hcd :=
    { toFun := fun z ↦ ⟨z.1.1, z.1.2, z.2⟩
      invFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrange : LinearMap.range g = persistentSubmodule F (hxc.trans hcd) := by
    rw [← map_persistentSubmodule F hxc hcd]
    ext y
    simp only [LinearMap.mem_range, Subtype.exists, Submodule.mem_map]
    exact ⟨fun ⟨w, hw, hwy⟩ ↦ ⟨w, hw, hwy⟩, fun ⟨w, hw, hwy⟩ ↦ ⟨w, hw, hwy⟩⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, hker.finrank_eq, ← persistentBetti_def F (hxc.trans hcd),
    ← persistentBetti_def F hxc] at hrk
  exact hrk

private lemma finrank_quot_rectSubmodule_add (F : ℝ ⥤ ModuleCat.{u} K) {a b c d : ℝ}
    [FiniteDimensional K (F.obj c)]
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    Module.finrank K (rectSubmodule F hbc hcd ⧸
        (rectSubmodule F (hab.trans hbc) hcd).comap (rectSubmodule F hbc hcd).subtype) +
        persistentBetti F (hab.trans hbc) + persistentBetti F (hbc.trans hcd) =
      persistentBetti F hbc + persistentBetti F ((hab.trans hbc).trans hcd) := by
  let V := rectSubmodule F hbc hcd
  let U := rectSubmodule F (hab.trans hbc) hcd
  have hUV : U ≤ V := inf_le_inf_right _ (persistentSubmodule_mono_left F hab hbc)
  have hcomap : U.comap V.subtype ≃ₗ[K] U :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩
      invFun := fun z ↦ ⟨⟨z.1, hUV z.2⟩, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hq := Submodule.finrank_quotient_add_finrank (U.comap V.subtype)
  rw [hcomap.finrank_eq] at hq
  dsimp only [U, V] at hq
  have hb := finrank_rectSubmodule_add F hbc hcd
  have ha := finrank_rectSubmodule_add F (hab.trans hbc) hcd
  omega

private lemma finrank_quot_rectSubmodule_le_of_interleaving
    {F G : ℝ ⥤ ModuleCat.{u} K} {v : ℝ} {hv : 0 ≤ v} (I : Interleaving F G hv)
    {a b c d : ℝ}
    [FiniteDimensional K (F.obj b)] [FiniteDimensional K (G.obj (c - v))]
    (hab : a ≤ b) (hbc : b + 2 * v ≤ c) (hcd : c ≤ d) :
    let hbcF : b ≤ c := by linarith
    let hacF : a ≤ c := hab.trans hbcF
    let ha'b' : a - v ≤ b + v := by linarith
    let hb'c' : b + v ≤ c - v := by linarith
    let hc'd' : c - v ≤ d + v := by linarith
    let ha'c' : a - v ≤ c - v := ha'b'.trans hb'c'
    Module.finrank K (rectSubmodule F hbcF hcd ⧸
        (rectSubmodule F hacF hcd).comap (rectSubmodule F hbcF hcd).subtype) ≤
      Module.finrank K (rectSubmodule G hb'c' hc'd' ⧸
        (rectSubmodule G ha'c' hc'd').comap (rectSubmodule G hb'c' hc'd').subtype) := by
  intro hbcF hacF ha'b' hb'c' hc'd' ha'c'
  have hbd : b ≤ d := hbcF.trans hcd
  let VF := rectSubmodule F hbcF hcd
  let UF := rectSubmodule F hacF hcd
  let VG := rectSubmodule G hb'c' hc'd'
  let UG := rectSubmodule G ha'c' hc'd'
  let WF := LinearMap.ker (F.map (homOfLE hbd)).hom
  let L₀ : WF →ₗ[K] VF :=
    { toFun := fun w ↦ ⟨(F.map (homOfLE hbcF)).hom w.1, ⟨w.1, rfl⟩, by
        change (F.map (homOfLE hcd)).hom ((F.map (homOfLE hbcF)).hom w.1) = 0
        rw [← ModuleCat.comp_apply, ← F.map_comp]
        exact LinearMap.mem_ker.mp w.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  let L : WF →ₗ[K] (VF ⧸ UF.comap VF.subtype) := (UF.comap VF.subtype).mkQ.comp L₀
  have hL_surj : Function.Surjective L := by
    intro q
    induction q using Quotient.inductionOn' with | h v_q =>
      rcases v_q with ⟨y, ⟨x, hxy⟩, hyker⟩
      have hx : x ∈ WF := by
        rw [LinearMap.mem_ker]
        have hcomp : (F.map (homOfLE hbd)).hom x =
            (F.map (homOfLE hcd)).hom ((F.map (homOfLE hbcF)).hom x) := by
          simp only [← ModuleCat.comp_apply, ← F.map_comp]; rfl
        rw [hcomp, hxy]
        exact LinearMap.mem_ker.mp hyker
      refine ⟨⟨x, hx⟩, Quotient.sound' ?_⟩
      rw [Submodule.quotientRel_def, Submodule.mem_comap]
      simp [L₀, hxy]
  let θ₀ : WF →ₗ[K] G.obj (b + v) :=
    { toFun := fun w ↦ (I.φ b).hom w.1
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
  let Θ : WF →ₗ[K] VG :=
    { toFun := fun w ↦ ⟨(G.map (homOfLE hb'c')).hom (θ₀ w), ⟨θ₀ w, rfl⟩, by
        have hcomp :
            (I.φ b ≫ G.map (homOfLE hb'c') ≫ G.map (homOfLE hc'd')).hom w.1 =
              (F.map (homOfLE hbd) ≫ I.φ d ≫
                G.map (homOfLE (by linarith : d + v ≤ d + v))).hom w.1 := by
          rw [← G.map_comp, I.naturality_φ_assoc hbd, ← G.map_comp]
          rfl
        change (G.map (homOfLE hc'd')).hom ((G.map (homOfLE hb'c')).hom ((I.φ b).hom w.1)) = 0
        have hlhs :
            (G.map (homOfLE hc'd')).hom ((G.map (homOfLE hb'c')).hom ((I.φ b).hom w.1)) =
              (I.φ b ≫ G.map (homOfLE hb'c') ≫ G.map (homOfLE hc'd')).hom w.1 := rfl
        rw [hlhs, hcomp]
        change (G.map (homOfLE _)).hom ((I.φ d).hom ((F.map (homOfLE hbd)).hom w.1)) = 0
        rw [LinearMap.mem_ker.mp w.2, map_zero, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  let M : WF →ₗ[K] (VG ⧸ UG.comap VG.subtype) := (UG.comap VG.subtype).mkQ.comp Θ
  have hker_le : LinearMap.ker M ≤ LinearMap.ker L := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    have hmem : Θ w ∈ UG.comap VG.subtype := (Submodule.Quotient.mk_eq_zero _).mp hw
    have hw_UG : (Θ w).1 ∈ UG := hmem
    rcases hw_UG.1 with ⟨z, hz⟩
    have hshift :
        (I.ψ (c - v) ≫ F.map (homOfLE (by linarith : (c - v) + v ≤ c))).hom (Θ w).1 =
          (F.map (homOfLE hbcF)).hom w.1 := by
      have h1 :
          (I.φ b ≫ G.map (homOfLE hb'c') ≫ I.ψ (c - v) ≫
            F.map (homOfLE (by linarith : (c - v) + v ≤ c))).hom w.1 =
            (I.ψ (c - v) ≫ F.map (homOfLE (by linarith : (c - v) + v ≤ c))).hom (Θ w).1 := rfl
      have h2 :
          (I.φ b ≫ G.map (homOfLE hb'c') ≫ I.ψ (c - v) ≫
            F.map (homOfLE (by linarith : (c - v) + v ≤ c))).hom w.1 =
            (F.map (homOfLE hbcF)).hom w.1 := by
        rw [I.naturality_ψ_assoc hb'c', I.φ_ψ_assoc, ← F.map_comp, ← F.map_comp]
        rfl
      rw [← h1, h2]
    have hpush :
        (I.ψ (c - v) ≫ F.map (homOfLE (by linarith : (c - v) + v ≤ c))).hom
            ((G.map (homOfLE ha'c')).hom z) =
          (F.map (homOfLE hacF)).hom
            ((I.ψ (a - v) ≫ F.map (homOfLE (by linarith : (a - v) + v ≤ a))).hom z) := by
      have h1 :
          (G.map (homOfLE ha'c') ≫ I.ψ (c - v) ≫
            F.map (homOfLE (by linarith : (c - v) + v ≤ c))).hom z =
            (I.ψ (c - v) ≫ F.map (homOfLE (by linarith : (c - v) + v ≤ c))).hom
              ((G.map (homOfLE ha'c')).hom z) := rfl
      have h2 :
          (I.ψ (a - v) ≫ F.map (homOfLE (by linarith : (a - v) + v ≤ a)) ≫
            F.map (homOfLE hacF)).hom z =
            (F.map (homOfLE hacF)).hom
              ((I.ψ (a - v) ≫ F.map (homOfLE (by linarith : (a - v) + v ≤ a))).hom z) := rfl
      rw [← h1, ← h2, I.naturality_ψ_assoc ha'c', ← F.map_comp, ← F.map_comp]
      rfl
    have hin_range : (F.map (homOfLE hbcF)).hom w.1 ∈ persistentSubmodule F hacF := by
      change ∃ x : F.obj a, (F.map (homOfLE hacF)).hom x = (F.map (homOfLE hbcF)).hom w.1
      rw [← hshift, ← hz, hpush]
      exact ⟨_, rfl⟩
    have hin_ker : (F.map (homOfLE hbcF)).hom w.1 ∈ LinearMap.ker (F.map (homOfLE hcd)).hom := by
      rw [LinearMap.mem_ker, ← ModuleCat.comp_apply, ← F.map_comp]
      exact LinearMap.mem_ker.mp w.2
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨hin_range, hin_ker⟩
  let qMap : (WF ⧸ LinearMap.ker M) →ₗ[K] (VF ⧸ UF.comap VF.subtype) :=
    Submodule.liftQ (LinearMap.ker M) L hker_le
  have hqSurj : Function.Surjective qMap := fun y ↦ by
    obtain ⟨w, hw⟩ := hL_surj y
    exact ⟨Submodule.Quotient.mk w, hw⟩
  have hle1 : Module.finrank K (VF ⧸ UF.comap VF.subtype) ≤
      Module.finrank K (LinearMap.range M) := by
    have hsurj2 :
        Function.Surjective (qMap.comp (LinearMap.quotKerEquivRange M).symm.toLinearMap) :=
      hqSurj.comp (LinearMap.quotKerEquivRange M).symm.surjective
    exact LinearMap.finrank_le_finrank_of_surjective hsurj2
  exact hle1.trans (Submodule.finrank_le (LinearMap.range M))

private lemma rectCount_le_of_interleaving {F G : ℝ ⥤ ModuleCat.{u} K}
    (hF : IsFiniteTypePersistenceModule F) (hbF : IsBoundedBelowPersistenceModule F)
    (hG : IsFiniteTypePersistenceModule G) (hbG : IsBoundedBelowPersistenceModule G)
    {ε : ℝ≥0} (I : Interleaving F G (monotone_shift_nonneg Preorder.monotone_realShiftRay ε))
    {S₁ S₂ : Finset ℝ}
    (hS₁ : ∀ (s t : ℝ) (hst : s ≤ t), s ∉ S₁ → t ∉ S₁ →
      (tameBarcode F hF hbF).persistentCount s t = persistentBetti F hst)
    (hS₂ : ∀ (s t : ℝ) (hst : s ≤ t), s ∉ S₂ → t ∉ S₂ →
      (tameBarcode G hG hbG).persistentCount s t = persistentBetti G hst)
    {a b c d : ℝ} (hab : a ≤ b) (hbc : b + 2 * (ε : ℝ) ≤ c) (hcd : c ≤ d)
    (ha₁ : a ∉ S₁) (hb₁ : b ∉ S₁) (hc₁ : c ∉ S₁) (hd₁ : d ∉ S₁)
    (ha₂ : a - (ε : ℝ) ∉ S₂) (hb₂ : b + (ε : ℝ) ∉ S₂)
    (hc₂ : c - (ε : ℝ) ∉ S₂) (hd₂ : d + (ε : ℝ) ∉ S₂) :
    (tameBarcode F hF hbF).rectCount a b c d ≤
      (tameBarcode G hG hbG).rectCount (a - ε) (b + ε) (c - ε) (d + ε) := by
  have hfdF := (isTamePersistenceModule_iff.mp hF.isTamePersistenceModule).1
  have hfdG := (isTamePersistenceModule_iff.mp hG.isTamePersistenceModule).1
  have hbcF : b ≤ c := by linarith [ε.coe_nonneg]
  have hacF : a ≤ c := hab.trans hbcF
  have ha'b' : a - (ε : ℝ) ≤ b + (ε : ℝ) := by linarith [ε.coe_nonneg]
  have hb'c' : b + (ε : ℝ) ≤ c - (ε : ℝ) := by linarith
  have hc'd' : c - (ε : ℝ) ≤ d + (ε : ℝ) := by linarith [ε.coe_nonneg]
  have ha'c' : a - (ε : ℝ) ≤ c - (ε : ℝ) := ha'b'.trans hb'c'
  have hle :
      Module.finrank K (rectSubmodule F hbcF hcd ⧸
        (rectSubmodule F (hab.trans hbcF) hcd).comap (rectSubmodule F hbcF hcd).subtype) ≤
      Module.finrank K (rectSubmodule G hb'c' hc'd' ⧸
        (rectSubmodule G (ha'b'.trans hb'c') hc'd').comap
          (rectSubmodule G hb'c' hc'd').subtype) :=
    finrank_quot_rectSubmodule_le_of_interleaving I hab hbc hcd
  have hF_eq := finrank_quot_rectSubmodule_add F hab hbcF hcd
  have hG_eq := finrank_quot_rectSubmodule_add G ha'b' hb'c' hc'd'
  have hincF := (tameBarcode F hF hbF).persistentCount_add_eq hab hcd
  have hincG := (tameBarcode G hG hbG).persistentCount_add_eq ha'b' hc'd'
  rw [hS₁ b c hbcF hb₁ hc₁, hS₁ a d (hacF.trans hcd) ha₁ hd₁,
    hS₁ a c hacF ha₁ hc₁, hS₁ b d (hbcF.trans hcd) hb₁ hd₁] at hincF
  rw [hS₂ (b + ε) (c - ε) hb'c' hb₂ hc₂, hS₂ (a - ε) (d + ε) (ha'c'.trans hc'd') ha₂ hd₂,
    hS₂ (a - ε) (c - ε) ha'c' ha₂ hc₂,
    hS₂ (b + ε) (d + ε) (hb'c'.trans hc'd') hb₂ hd₂] at hincG
  omega

end BoxLemma

section EssentialAndLocalMatching

variable {K : Type u} [Field K]

private lemma exists_mem_Ioo_notMem_finset {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ x : ℝ, a < x ∧ x < b ∧ x ∉ S := by
  by_contra hall; push Not at hall
  have hsub : Set.Ioo a b ⊆ (S : Set ℝ) := fun x hx ↦ hall x hx.1 hx.2
  exact Set.Infinite.not_finite (Set.Ioo_infinite hab) (S.finite_toSet.subset hsub)

private lemma exists_small_pos_avoiding (L : ℝ) (hL : 0 < L) (C Z : Finset ℝ) :
    ∃ η : ℝ, 0 < η ∧ η < L ∧ ∀ c ∈ C, ∀ z ∈ Z, c ≠ z → η < |c - z| := by
  classical
  let diffs : Finset ℝ :=
    ((C ×ˢ Z).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ |p.1 - p.2|
  let cand : Finset ℝ := insert L diffs
  have hne : cand.Nonempty := ⟨L, Finset.mem_insert_self _ _⟩
  let η : ℝ := cand.min' hne / 2
  have hpos : 0 < cand.min' hne := by
    have hmem := cand.min'_mem hne
    rcases Finset.mem_insert.mp hmem with heq | hmem
    · rw [heq]; exact hL
    · obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hmem
      rw [← hp_eq]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
  refine ⟨η, half_pos hpos, ?_, fun c hc z hz hcz ↦ ?_⟩
  · have hle := cand.min'_le L (Finset.mem_insert_self _ _)
    dsimp [η]; linarith
  · have hm : |c - z| ∈ cand := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(c, z), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hc, hz⟩, hcz⟩, rfl⟩)
    have hle := cand.min'_le _ hm
    dsimp [η]; linarith

private lemma persistentCount_eq_card_essential_le
    (D : AlgebraicTopology.ExtendedPersistenceDiagram)
    {s t : ℝ} (ht : ∀ q ∈ D.finitePoints, q.2 ≤ t) :
    D.persistentCount s t =
      (Finset.univ.filter fun i : Fin D.essentialCard ↦ D.toEssentialFamily i ≤ s).card := by
  classical
  rw [D.persistentCount_def, ← D.points_eq_map_finitePoints_add_map_essentialBirths,
    Multiset.filter_add, Multiset.card_add, Multiset.filter_map, Multiset.card_map,
    Multiset.filter_map, Multiset.card_map]
  have hfin0 : (D.finitePoints.filter
      ((fun p ↦ p.1 ≤ s ∧ (t : WithTop ℝ) < p.2) ∘
        fun q : ℝ × ℝ ↦ (q.1, (q.2 : WithTop ℝ)))).card = 0 := by
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    rintro q hq ⟨_, hlt⟩
    exact not_lt_of_ge (ht q hq) (WithTop.coe_lt_coe.mp hlt)
  rw [hfin0, zero_add, ← D.multiset_map_toEssentialFamily, Multiset.filter_map, Multiset.card_map]
  simp only [Finset.card_def, Finset.filter_val, Function.comp_def, WithTop.coe_lt_top, and_true]

private lemma essentialCard_filter_le_of_interleaving {F G : ℝ ⥤ ModuleCat.{u} K}
    (hF : IsFiniteTypePersistenceModule F) (hbF : IsBoundedBelowPersistenceModule F)
    (hG : IsFiniteTypePersistenceModule G) (hbG : IsBoundedBelowPersistenceModule G)
    {ε : ℝ≥0} (I : Interleaving F G (monotone_shift_nonneg Preorder.monotone_realShiftRay ε))
    (x : ℝ) :
    (Finset.univ.filter fun i : Fin (tameBarcode F hF hbF).essentialCard ↦
        (tameBarcode F hF hbF).toEssentialFamily i ≤ x).card ≤
      (Finset.univ.filter fun j : Fin (tameBarcode G hG hbG).essentialCard ↦
        (tameBarcode G hG hbG).toEssentialFamily j ≤ x + (ε : ℝ)).card := by
  classical
  let D₁ := tameBarcode F hF hbF
  let D₂ := tameBarcode G hG hbG
  obtain ⟨S₁, hS₁⟩ := exists_finset_persistentCount_tameBarcode_eq_persistentBetti F hF hbF
  obtain ⟨S₂, hS₂⟩ := exists_finset_persistentCount_tameBarcode_eq_persistentBetti G hG hbG
  let ess₂Fin : Finset ℝ := D₂.essentialBirths.toFinset
  obtain ⟨η, hη_pos, _, hη_sep⟩ := exists_small_pos_avoiding 1 zero_lt_one {x + (ε : ℝ)} ess₂Fin
  let S_avoid : Finset ℝ := S₁ ∪ S₂.image (· - (ε : ℝ))
  obtain ⟨s, hxs, hsη, hs_avoid⟩ := exists_mem_Ioo_notMem_finset (lt_add_of_pos_right x hη_pos)
    S_avoid
  have hs₁ : s ∉ S₁ := fun h ↦ hs_avoid (Finset.mem_union_left _ h)
  have hs₂ : s + (ε : ℝ) ∉ S₂ := fun h ↦ hs_avoid (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨s + ε, h, by ring⟩))
  let allD : Finset ℝ :=
    ((D₁.finitePoints + D₂.finitePoints).map fun q : ℝ × ℝ ↦ q.2).toFinset
  let M : ℝ := max (s + 1) (if hne : allD.Nonempty then allD.max' hne + 1 else 1)
  let T_avoid : Finset ℝ := S₁.image (· - 2 * (ε : ℝ)) ∪ S₂.image (· - (ε : ℝ))
  obtain ⟨t, hMt, _, ht_avoid⟩ := exists_mem_Ioo_notMem_finset (lt_add_one M) T_avoid
  have ht₁ : t + 2 * (ε : ℝ) ∉ S₁ := fun h ↦ ht_avoid (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨t + 2 * ε, h, by ring⟩))
  have ht₂ : t + (ε : ℝ) ∉ S₂ := fun h ↦ ht_avoid (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨t + ε, h, by ring⟩))
  have hall₁ : ∀ q ∈ D₁.finitePoints, q.2 ≤ t + 2 * (ε : ℝ) := fun q hq ↦ by
    have hmem : q.2 ∈ allD := Multiset.mem_toFinset.mpr
      (Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (Or.inl hq)))
    have hne : allD.Nonempty := ⟨q.2, hmem⟩
    have hle : q.2 ≤ allD.max' hne := Finset.le_max' allD q.2 hmem
    have hM1 : allD.max' hne + 1 ≤ M := by
      dsimp only [M]; rw [dite_eq_left hne]; exact le_max_right _ _
    linarith [ε.coe_nonneg]
  have hall₂ : ∀ q ∈ D₂.finitePoints, q.2 ≤ t + (ε : ℝ) := fun q hq ↦ by
    have hmem : q.2 ∈ allD := Multiset.mem_toFinset.mpr
      (Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (Or.inr hq)))
    have hne : allD.Nonempty := ⟨q.2, hmem⟩
    have hle : q.2 ≤ allD.max' hne := Finset.le_max' allD q.2 hmem
    have hM1 : allD.max' hne + 1 ≤ M := by
      dsimp only [M]; rw [dite_eq_left hne]; exact le_max_right _ _
    linarith [ε.coe_nonneg]
  have hst : s ≤ t := by
    have hM2 : s + 1 ≤ M := le_max_left _ _
    linarith
  have hle_cnt₁ : (Finset.univ.filter fun i : Fin D₁.essentialCard ↦
      D₁.toEssentialFamily i ≤ x).card ≤ D₁.persistentCount s (t + 2 * (ε : ℝ)) := by
    rw [persistentCount_eq_card_essential_le D₁ hall₁]
    exact Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans hxs.le
  have hle_cnt₂ : D₂.persistentCount (s + (ε : ℝ)) (t + (ε : ℝ)) ≤
      (Finset.univ.filter fun j : Fin D₂.essentialCard ↦
        D₂.toEssentialFamily j ≤ x + (ε : ℝ)).card := by
    rw [persistentCount_eq_card_essential_le D₂ hall₂]
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hgt; push Not at hgt
    have hmem : D₂.toEssentialFamily j ∈ ess₂Fin :=
      Multiset.mem_toFinset.mpr (D₂.toEssentialFamily_mem j)
    have hgap := hη_sep (x + ε) (Finset.mem_singleton_self _) (D₂.toEssentialFamily j) hmem
      hgt.ne
    rw [abs_of_neg (by linarith)] at hgap
    linarith
  have hbd := BoundedInterleaving.ofInterleaving I (t + (ε : ℝ))
  have hfdG := (isTamePersistenceModule_iff.mp hG.isTamePersistenceModule).1
    (t + Preorder.realShiftRay ε)
  have hero := hbd.persistentBetti_add_two_smul_le hst (le_refl (t + Preorder.realShiftRay ε))
  have hst₁ : s ≤ t + 2 * (ε : ℝ) := by linarith [ε.coe_nonneg]
  have hst₂ : s + (ε : ℝ) ≤ t + (ε : ℝ) := by linarith
  have hero' : persistentBetti F hst₁ ≤ persistentBetti G hst₂ := by
    convert hero using 1 <;> simp [Preorder.realShiftRay_apply]; ring_nf
  rw [← hS₁ s (t + 2 * (ε : ℝ)) hst₁ hs₁ ht₁,
    ← hS₂ (s + (ε : ℝ)) (t + (ε : ℝ)) hst₂ hs₂ ht₂] at hero'
  exact hle_cnt₁.trans (hero'.trans hle_cnt₂)

/-- Any `ε`-interleaving between bounded-below finite-type persistence modules induces an `ε`-close
monotone bijection between their essential birth times. -/
theorem extendedBottleneckDist_tameBarcode_le_of_interleaving_essential
    {F G : ℝ ⥤ ModuleCat.{u} K}
    (hF : IsFiniteTypePersistenceModule F) (hbF : IsBoundedBelowPersistenceModule F)
    (hG : IsFiniteTypePersistenceModule G) (hbG : IsBoundedBelowPersistenceModule G)
    {ε : ℝ≥0} (I : Interleaving F G (monotone_shift_nonneg Preorder.monotone_realShiftRay ε)) :
    ∃ h : (tameBarcode F hF hbF).essentialCard = (tameBarcode G hG hbG).essentialCard,
      ∀ i : Fin (tameBarcode F hF hbF).essentialCard,
        ‖(tameBarcode F hF hbF).toEssentialFamily i -
          (tameBarcode G hG hbG).toEssentialFamily (finCongr h i)‖ ≤ (ε : ℝ) := by
  classical
  let D₁ := tameBarcode F hF hbF
  let D₂ := tameBarcode G hG hbG
  let allE : Finset ℝ := (D₁.essentialBirths + D₂.essentialBirths).toFinset
  let M : ℝ := if hne : allE.Nonempty then allE.max' hne + 1 else 0
  have h12 : D₁.essentialCard ≤ D₂.essentialCard := by
    have hc := essentialCard_filter_le_of_interleaving hF hbF hG hbG I M
    have heq₁ : (Finset.univ.filter fun i : Fin D₁.essentialCard ↦
        D₁.toEssentialFamily i ≤ M).card = D₁.essentialCard := by
      rw [Finset.filter_true_of_mem fun i _ ↦ ?_, Finset.card_fin]
      have hmem : D₁.toEssentialFamily i ∈ allE := Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inl (D₁.toEssentialFamily_mem i)))
      have hne : allE.Nonempty := ⟨_, hmem⟩
      have hle := Finset.le_max' allE _ hmem
      dsimp only [M]; rw [dite_eq_left hne]; linarith
    rw [heq₁] at hc
    exact hc.trans (by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin D₂.essentialCard))
        (fun j ↦ D₂.toEssentialFamily j ≤ M + (ε : ℝ)))
  have h21 : D₂.essentialCard ≤ D₁.essentialCard := by
    have hc := essentialCard_filter_le_of_interleaving hG hbG hF hbF I.symm M
    have heq₂ : (Finset.univ.filter fun j : Fin D₂.essentialCard ↦
        D₂.toEssentialFamily j ≤ M).card = D₂.essentialCard := by
      rw [Finset.filter_true_of_mem fun j _ ↦ ?_, Finset.card_fin]
      have hmem : D₂.toEssentialFamily j ∈ allE := Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inr (D₂.toEssentialFamily_mem j)))
      have hne : allE.Nonempty := ⟨_, hmem⟩
      have hle := Finset.le_max' allE _ hmem
      dsimp only [M]; rw [dite_eq_left hne]; linarith
    rw [heq₂] at hc
    exact hc.trans (by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin D₁.essentialCard))
        (fun i ↦ D₁.toEssentialFamily i ≤ M + (ε : ℝ)))
  have hcard : D₁.essentialCard = D₂.essentialCard := le_antisymm h12 h21
  refine ⟨hcard, fun i ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  have h_le_right : D₂.toEssentialFamily (finCongr hcard i) ≤ D₁.toEssentialFamily i + ε := by
    by_contra hgt; push Not at hgt
    have hc := essentialCard_filter_le_of_interleaving hF hbF hG hbG I (D₁.toEssentialFamily i)
    change (Finset.univ.filter fun k : Fin D₁.essentialCard ↦
        D₁.toEssentialFamily k ≤ D₁.toEssentialFamily i).card ≤
      (Finset.univ.filter fun j : Fin D₂.essentialCard ↦
        D₂.toEssentialFamily j ≤ D₁.toEssentialFamily i + (ε : ℝ)).card at hc
    have hge : i.1 + 1 ≤ (Finset.univ.filter fun k : Fin D₁.essentialCard ↦
        D₁.toEssentialFamily k ≤ D₁.toEssentialFamily i).card := by
      have hsub : (Finset.univ.filter fun k : Fin D₁.essentialCard ↦ k.1 ≤ i.1) ⊆
          (Finset.univ.filter fun k : Fin D₁.essentialCard ↦
            D₁.toEssentialFamily k ≤ D₁.toEssentialFamily i) := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact D₁.monotone_toEssentialFamily (Fin.le_def.mpr hk)
      have hcard_lt : (Finset.univ.filter fun k : Fin D₁.essentialCard ↦ k.1 ≤ i.1).card =
          i.1 + 1 := by
        have himg : (Finset.univ.filter fun k : Fin D₁.essentialCard ↦ k.1 ≤ i.1) =
            (Finset.range (i.1 + 1)).attach.image fun k ↦
              ⟨k.1, (Finset.mem_range.mp k.2).trans_le (Nat.succ_le_of_lt i.isLt)⟩ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hk ↦ ⟨k.1, Nat.lt_succ_of_le hk, Fin.ext rfl⟩,
            fun ⟨m, hm, hmk⟩ ↦ by rw [← hmk]; exact Nat.lt_succ_iff.mp hm⟩
        rw [himg, Finset.card_image_of_injective _ fun a b hab ↦
            Subtype.ext (Fin.ext_iff.mp hab),
          Finset.card_attach, Finset.card_range]
      exact hcard_lt ▸ Finset.card_le_card hsub
    have hlt : (Finset.univ.filter fun j : Fin D₂.essentialCard ↦
        D₂.toEssentialFamily j ≤ D₁.toEssentialFamily i + (ε : ℝ)).card ≤ i.1 := by
      have hsub : (Finset.univ.filter fun j : Fin D₂.essentialCard ↦
          D₂.toEssentialFamily j ≤ D₁.toEssentialFamily i + (ε : ℝ)) ⊆
          (Finset.univ.filter fun j : Fin D₂.essentialCard ↦ j.1 < i.1) := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hgej; push Not at hgej
        have hle := D₂.monotone_toEssentialFamily (show finCongr hcard i ≤ j from hgej)
        linarith
      have hcard_lt : (Finset.univ.filter fun j : Fin D₂.essentialCard ↦ j.1 < i.1).card ≤
          i.1 := by
        have hsub2 : ((Finset.univ.filter fun j : Fin D₂.essentialCard ↦ j.1 < i.1).image
            Fin.val) ⊆ Finset.range i.1 := fun x hx ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        have hinj : Function.Injective (Fin.val : Fin D₂.essentialCard → ℕ) := Fin.val_injective
        rw [← Finset.card_image_of_injective _ hinj]
        exact (Finset.card_le_card hsub2).trans (Finset.card_range i.1).le
      exact (Finset.card_le_card hsub).trans hcard_lt
    omega
  have h_le_left : D₁.toEssentialFamily i ≤ D₂.toEssentialFamily (finCongr hcard i) + ε := by
    by_contra hgt; push Not at hgt
    have hc := essentialCard_filter_le_of_interleaving hG hbG hF hbF I.symm
      (D₂.toEssentialFamily (finCongr hcard i))
    change (Finset.univ.filter fun j : Fin D₂.essentialCard ↦
        D₂.toEssentialFamily j ≤ D₂.toEssentialFamily (finCongr hcard i)).card ≤
      (Finset.univ.filter fun k : Fin D₁.essentialCard ↦
        D₁.toEssentialFamily k ≤ D₂.toEssentialFamily (finCongr hcard i) + (ε : ℝ)).card at hc
    have hge : i.1 + 1 ≤ (Finset.univ.filter fun j : Fin D₂.essentialCard ↦
        D₂.toEssentialFamily j ≤ D₂.toEssentialFamily (finCongr hcard i)).card := by
      have hsub : (Finset.univ.filter fun j : Fin D₂.essentialCard ↦ j.1 ≤ i.1) ⊆
          (Finset.univ.filter fun j : Fin D₂.essentialCard ↦
            D₂.toEssentialFamily j ≤ D₂.toEssentialFamily (finCongr hcard i)) := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact D₂.monotone_toEssentialFamily (Fin.le_def.mpr hj)
      have hcard_lt : (Finset.univ.filter fun j : Fin D₂.essentialCard ↦ j.1 ≤ i.1).card =
          i.1 + 1 := by
        have himg : (Finset.univ.filter fun j : Fin D₂.essentialCard ↦ j.1 ≤ i.1) =
            (Finset.range (i.1 + 1)).attach.image fun k ↦
              ⟨k.1, (Finset.mem_range.mp k.2).trans_le
                (Nat.succ_le_of_lt (hcard ▸ i.isLt))⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hj ↦ ⟨j.1, Nat.lt_succ_of_le hj, Fin.ext rfl⟩,
            fun ⟨m, hm, hmj⟩ ↦ by rw [← hmj]; exact Nat.lt_succ_iff.mp hm⟩
        rw [himg, Finset.card_image_of_injective _ fun a b hab ↦
            Subtype.ext (Fin.ext_iff.mp hab),
          Finset.card_attach, Finset.card_range]
      exact hcard_lt ▸ Finset.card_le_card hsub
    have hlt : (Finset.univ.filter fun k : Fin D₁.essentialCard ↦
        D₁.toEssentialFamily k ≤ D₂.toEssentialFamily (finCongr hcard i) + (ε : ℝ)).card ≤
        i.1 := by
      have hsub : (Finset.univ.filter fun k : Fin D₁.essentialCard ↦
          D₁.toEssentialFamily k ≤ D₂.toEssentialFamily (finCongr hcard i) + (ε : ℝ)) ⊆
          (Finset.univ.filter fun k : Fin D₁.essentialCard ↦ k.1 < i.1) := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hgek; push Not at hgek
        have hle := D₁.monotone_toEssentialFamily (show i ≤ k from hgek)
        linarith
      have hcard_lt : (Finset.univ.filter fun k : Fin D₁.essentialCard ↦ k.1 < i.1).card ≤
          i.1 := by
        have hsub2 : ((Finset.univ.filter fun k : Fin D₁.essentialCard ↦ k.1 < i.1).image
            Fin.val) ⊆ Finset.range i.1 := fun x hx ↦ by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        have hinj : Function.Injective (Fin.val : Fin D₁.essentialCard → ℕ) := Fin.val_injective
        rw [← Finset.card_image_of_injective _ hinj]
        exact (Finset.card_le_card hsub2).trans (Finset.card_range i.1).le
      exact (Finset.card_le_card hsub).trans hcard_lt
    omega
  constructor <;> linarith

private lemma count_le_filter_dist_of_span {F G : ℝ ⥤ ModuleCat.{u} K}
    (hF : IsFiniteTypePersistenceModule F) (hbF : IsBoundedBelowPersistenceModule F)
    (hG : IsFiniteTypePersistenceModule G) (hbG : IsBoundedBelowPersistenceModule G)
    {ε : ℝ≥0} (_hε : 0 < (ε : ℝ))
    (I : Interleaving F G (monotone_shift_nonneg Preorder.monotone_realShiftRay ε))
    {p : ℝ × ℝ} (_hp : p ∈ (tameBarcode F hF hbF).finitePoints)
    (hspan : 2 * (ε : ℝ) < p.2 - p.1) :
    Multiset.count p (tameBarcode F hF hbF).finitePoints ≤
      ((tameBarcode G hG hbG).finitePoints.filter fun q ↦ dist p q ≤ (ε : ℝ)).card := by
  classical
  let D₁ := tameBarcode F hF hbF
  let D₂ := tameBarcode G hG hbG
  obtain ⟨S₁, hS₁⟩ := exists_finset_persistentCount_tameBarcode_eq_persistentBetti F hF hbF
  obtain ⟨S₂, hS₂⟩ := exists_finset_persistentCount_tameBarcode_eq_persistentBetti G hG hbG
  let allCoords : Finset ℝ :=
    ((D₁.finitePoints + D₂.finitePoints).map (fun q : ℝ × ℝ ↦ q.1) +
      (D₁.finitePoints + D₂.finitePoints).map (fun q : ℝ × ℝ ↦ q.2)).toFinset
  let centers : Finset ℝ :=
    {p.1, p.2, p.1 - (ε : ℝ), p.1 + (ε : ℝ), p.2 - (ε : ℝ), p.2 + (ε : ℝ)}
  let L : ℝ := ((p.2 - p.1) - 2 * (ε : ℝ)) / 3
  have hL : 0 < L := by dsimp [L]; linarith
  obtain ⟨η, hη_pos, hη_lt, hη_sep⟩ := exists_small_pos_avoiding L hL centers allCoords
  let S_avoid : Finset ℝ := S₁ ∪ S₂.image (· + (ε : ℝ)) ∪ S₂.image (· - (ε : ℝ))
  have mem_S_avoid_add : ∀ x, x ∉ S_avoid → x ∉ S₁ ∧ x - (ε : ℝ) ∉ S₂ ∧ x + (ε : ℝ) ∉ S₂ := by
    intro x hx
    refine ⟨fun h ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
      fun h ↦ hx (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨x - ε, h, by ring⟩))),
      fun h ↦ hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x + ε, h, by ring⟩))⟩
  obtain ⟨a, ha1, ha2, haA⟩ := exists_mem_Ioo_notMem_finset (sub_lt_self p.1 hη_pos) S_avoid
  obtain ⟨b, hb1, hb2, hbA⟩ := exists_mem_Ioo_notMem_finset (lt_add_of_pos_right p.1 hη_pos) S_avoid
  obtain ⟨c, hc1, hc2, hcA⟩ := exists_mem_Ioo_notMem_finset (sub_lt_self p.2 hη_pos) S_avoid
  obtain ⟨d, hd1, hd2, hdA⟩ := exists_mem_Ioo_notMem_finset (lt_add_of_pos_right p.2 hη_pos) S_avoid
  have hab : a ≤ b := by linarith
  have hbc : b + 2 * (ε : ℝ) ≤ c := by dsimp [L] at hη_lt; linarith
  have hcd : c ≤ d := by linarith
  have hbox := rectCount_le_of_interleaving hF hbF hG hbG I hS₁ hS₂ hab hbc hcd
    (mem_S_avoid_add a haA).1 (mem_S_avoid_add b hbA).1
    (mem_S_avoid_add c hcA).1 (mem_S_avoid_add d hdA).1
    (mem_S_avoid_add a haA).2.1 (mem_S_avoid_add b hbA).2.2
    (mem_S_avoid_add c hcA).2.1 (mem_S_avoid_add d hdA).2.2
  have hlhs : Multiset.count p D₁.finitePoints ≤ D₁.rectCount a b c d := by
    rw [Multiset.count_eq_card_filter_eq]
    refine D₁.card_filter_le_rectCount (fun x ↦ p = x) fun q _ hqp ↦ ?_
    rw [← hqp]
    exact ⟨ha2, hb1.le, hc2, hd1.le⟩
  have hrhs : D₂.rectCount (a - ε) (b + ε) (c - ε) (d + ε) ≤
      (D₂.finitePoints.filter fun q ↦ dist p q ≤ (ε : ℝ)).card := by
    refine D₂.rectCount_le_card_filter (fun q ↦ dist p q ≤ (ε : ℝ)) fun q hq hbox_q ↦ ?_
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_sub_le_iff, abs_sub_le_iff]
    have hq1 : q.1 ∈ allCoords := Multiset.mem_toFinset.mpr
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (Or.inr hq)))))
    have hq2 : q.2 ∈ allCoords := Multiset.mem_toFinset.mpr
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (Or.inr hq)))))
    have hL1 : p.1 - (ε : ℝ) ≤ q.1 := by
      by_contra hlt; push Not at hlt
      have hgap := hη_sep (p.1 - ε) (by simp [centers]) q.1 hq1 hlt.ne'
      rw [abs_of_pos (by linarith)] at hgap
      linarith [hbox_q.1]
    have hR1 : q.1 ≤ p.1 + (ε : ℝ) := by
      by_contra hlt; push Not at hlt
      have hgap := hη_sep (p.1 + ε) (by simp [centers]) q.1 hq1 hlt.ne
      rw [abs_of_neg (by linarith)] at hgap
      linarith [hbox_q.2.1]
    have hL2 : p.2 - (ε : ℝ) ≤ q.2 := by
      by_contra hlt; push Not at hlt
      have hgap := hη_sep (p.2 - ε) (by simp [centers]) q.2 hq2 hlt.ne'
      rw [abs_of_pos (by linarith)] at hgap
      linarith [hbox_q.2.2.1]
    have hR2 : q.2 ≤ p.2 + (ε : ℝ) := by
      by_contra hlt; push Not at hlt
      have hgap := hη_sep (p.2 + ε) (by simp [centers]) q.2 hq2 hlt.ne
      rw [abs_of_neg (by linarith)] at hgap
      linarith [hbox_q.2.2.2]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact hlhs.trans (hbox.trans hrhs)

private lemma filter_dist_le_count_of_gap {F G : ℝ ⥤ ModuleCat.{u} K}
    (hF : IsFiniteTypePersistenceModule F) (hbF : IsBoundedBelowPersistenceModule F)
    (hG : IsFiniteTypePersistenceModule G) (hbG : IsBoundedBelowPersistenceModule G)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    (I : Interleaving F G (monotone_shift_nonneg Preorder.monotone_realShiftRay ε))
    {p : ℝ × ℝ} (_hp : p ∈ (tameBarcode F hF hbF).finitePoints)
    (hspan : 4 * (ε : ℝ) < p.2 - p.1)
    (hsep : ∀ q ∈ (tameBarcode F hF hbF).finitePoints, q ≠ p → 4 * (ε : ℝ) < dist p q) :
    ((tameBarcode G hG hbG).finitePoints.filter fun q ↦ dist p q ≤ (ε : ℝ)).card ≤
      Multiset.count p (tameBarcode F hF hbF).finitePoints := by
  classical
  let D₁ := tameBarcode F hF hbF
  let D₂ := tameBarcode G hG hbG
  obtain ⟨S₁, hS₁⟩ := exists_finset_persistentCount_tameBarcode_eq_persistentBetti F hF hbF
  obtain ⟨S₂, hS₂⟩ := exists_finset_persistentCount_tameBarcode_eq_persistentBetti G hG hbG
  let L : ℝ := min (((p.2 - p.1) - 4 * (ε : ℝ)) / 3) (ε : ℝ)
  have hL : 0 < L := lt_min (by linarith) hε
  obtain ⟨η, hη_pos, hη_lt, _⟩ := exists_small_pos_avoiding L hL ∅ ∅
  let S_avoid : Finset ℝ := S₂ ∪ S₁.image (· + (ε : ℝ)) ∪ S₁.image (· - (ε : ℝ))
  have mem_S_avoid : ∀ x, x ∉ S_avoid → x ∉ S₂ ∧ x - (ε : ℝ) ∉ S₁ ∧ x + (ε : ℝ) ∉ S₁ := by
    intro x hx
    refine ⟨fun h ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
      fun h ↦ hx (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨x - ε, h, by ring⟩))),
      fun h ↦ hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x + ε, h, by ring⟩))⟩
  obtain ⟨a', ha'1, ha'2, ha'A⟩ :=
    exists_mem_Ioo_notMem_finset (sub_lt_self (p.1 - (ε : ℝ)) hη_pos) S_avoid
  obtain ⟨b', hb'1, hb'2, hb'A⟩ :=
    exists_mem_Ioo_notMem_finset (lt_add_of_pos_right (p.1 + (ε : ℝ)) hη_pos) S_avoid
  obtain ⟨c', hc'1, hc'2, hc'A⟩ :=
    exists_mem_Ioo_notMem_finset (sub_lt_self (p.2 - (ε : ℝ)) hη_pos) S_avoid
  obtain ⟨d', hd'1, hd'2, hd'A⟩ :=
    exists_mem_Ioo_notMem_finset (lt_add_of_pos_right (p.2 + (ε : ℝ)) hη_pos) S_avoid
  have ha'b' : a' ≤ b' := by linarith [ε.coe_nonneg]
  have hb'c' : b' + 2 * (ε : ℝ) ≤ c' := by
    have h1 := hη_lt.trans_le (min_le_left _ _)
    linarith
  have hc'd' : c' ≤ d' := by linarith [ε.coe_nonneg]
  have hbox := rectCount_le_of_interleaving hG hbG hF hbF I.symm hS₂ hS₁ ha'b' hb'c' hc'd'
    (mem_S_avoid a' ha'A).1 (mem_S_avoid b' hb'A).1
    (mem_S_avoid c' hc'A).1 (mem_S_avoid d' hd'A).1
    (mem_S_avoid a' ha'A).2.1 (mem_S_avoid b' hb'A).2.2
    (mem_S_avoid c' hc'A).2.1 (mem_S_avoid d' hd'A).2.2
  have hlhs : (D₂.finitePoints.filter fun q ↦ dist p q ≤ (ε : ℝ)).card ≤
      D₂.rectCount a' b' c' d' := by
    refine D₂.card_filter_le_rectCount (fun q ↦ dist p q ≤ (ε : ℝ)) fun q _ hq ↦ ?_
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_sub_le_iff, abs_sub_le_iff] at hq
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hrhs : D₁.rectCount (a' - ε) (b' + ε) (c' - ε) (d' + ε) ≤
      Multiset.count p D₁.finitePoints := by
    rw [Multiset.count_eq_card_filter_eq]
    refine D₁.rectCount_le_card_filter (fun x ↦ p = x) fun q hq hbox_q ↦ ?_
    by_contra hne
    have h4 := hsep q hq (Ne.symm hne)
    have hdist : dist p q ≤ 2 * (ε : ℝ) + η := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_sub_le_iff, abs_sub_le_iff]
      exact ⟨⟨by linarith [hbox_q.2.1], by linarith [hbox_q.1]⟩,
        ⟨by linarith [hbox_q.2.2.2], by linarith [hbox_q.2.2.1]⟩⟩
    have h2 := hη_lt.trans_le (min_le_right _ _)
    linarith
  exact hlhs.trans (hbox.trans hrhs)

private lemma exists_near_of_gt_two_mul {F G : ℝ ⥤ ModuleCat.{u} K}
    (hF : IsFiniteTypePersistenceModule F) (hbF : IsBoundedBelowPersistenceModule F)
    (hG : IsFiniteTypePersistenceModule G) (hbG : IsBoundedBelowPersistenceModule G)
    {ε : ℝ≥0} (I : Interleaving F G (monotone_shift_nonneg Preorder.monotone_realShiftRay ε))
    {q : ℝ × ℝ} (hq : q ∈ (tameBarcode G hG hbG).finitePoints)
    (hgap : 2 * (ε : ℝ) < q.2 - q.1) :
    ∃ p ∈ (tameBarcode F hF hbF).finitePoints, dist p q ≤ (ε : ℝ) := by
  classical
  let D₁ := tameBarcode F hF hbF
  let D₂ := tameBarcode G hG hbG
  obtain ⟨S₁, hS₁⟩ := exists_finset_persistentCount_tameBarcode_eq_persistentBetti F hF hbF
  obtain ⟨S₂, hS₂⟩ := exists_finset_persistentCount_tameBarcode_eq_persistentBetti G hG hbG
  let allCoords : Finset ℝ :=
    ((D₁.finitePoints + D₂.finitePoints).map (fun q : ℝ × ℝ ↦ q.1) +
      (D₁.finitePoints + D₂.finitePoints).map (fun q : ℝ × ℝ ↦ q.2)).toFinset
  let centers : Finset ℝ :=
    {q.1 - (ε : ℝ), q.1 + (ε : ℝ), q.2 - (ε : ℝ), q.2 + (ε : ℝ)}
  let L : ℝ := ((q.2 - q.1) - 2 * (ε : ℝ)) / 3
  have hL : 0 < L := by dsimp [L]; linarith
  obtain ⟨η, hη_pos, hη_lt, hη_sep⟩ := exists_small_pos_avoiding L hL centers allCoords
  let S_avoid : Finset ℝ := S₂ ∪ S₁.image (· + (ε : ℝ)) ∪ S₁.image (· - (ε : ℝ))
  have mem_S_avoid : ∀ x, x ∉ S_avoid → x ∉ S₂ ∧ x - (ε : ℝ) ∉ S₁ ∧ x + (ε : ℝ) ∉ S₁ := by
    intro x hx
    refine ⟨fun h ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
      fun h ↦ hx (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨x - ε, h, by ring⟩))),
      fun h ↦ hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x + ε, h, by ring⟩))⟩
  obtain ⟨a', ha'1, ha'2, ha'A⟩ := exists_mem_Ioo_notMem_finset (sub_lt_self q.1 hη_pos) S_avoid
  obtain ⟨b', hb'1, hb'2, hb'A⟩ :=
    exists_mem_Ioo_notMem_finset (lt_add_of_pos_right q.1 hη_pos) S_avoid
  obtain ⟨c', hc'1, hc'2, hc'A⟩ := exists_mem_Ioo_notMem_finset (sub_lt_self q.2 hη_pos) S_avoid
  obtain ⟨d', hd'1, hd'2, hd'A⟩ :=
    exists_mem_Ioo_notMem_finset (lt_add_of_pos_right q.2 hη_pos) S_avoid
  have hbox := rectCount_le_of_interleaving hG hbG hF hbF I.symm hS₂ hS₁
    (by linarith : a' ≤ b') (by dsimp [L] at hη_lt; linarith : b' + 2 * (ε : ℝ) ≤ c')
    (by linarith : c' ≤ d')
    (mem_S_avoid a' ha'A).1 (mem_S_avoid b' hb'A).1
    (mem_S_avoid c' hc'A).1 (mem_S_avoid d' hd'A).1
    (mem_S_avoid a' ha'A).2.1 (mem_S_avoid b' hb'A).2.2
    (mem_S_avoid c' hc'A).2.1 (mem_S_avoid d' hd'A).2.2
  have hpos : 0 < D₁.rectCount (a' - ε) (b' + ε) (c' - ε) (d' + ε) := by
    have hq_pos : 0 < Multiset.count q D₂.finitePoints := Multiset.count_pos.mpr hq
    have hle : Multiset.count q D₂.finitePoints ≤ D₂.rectCount a' b' c' d' := by
      rw [Multiset.count_eq_card_filter_eq]
      refine D₂.card_filter_le_rectCount (fun x ↦ q = x) fun p _ hpq ↦ ?_
      rw [← hpq]; exact ⟨ha'2, hb'1.le, hc'2, hd'1.le⟩
    dsimp only [D₁, D₂] at hq_pos hle ⊢
    exact (hq_pos.trans_le hle).trans_le hbox
  rw [D₁.rectCount_def, Multiset.card_pos_iff_exists_mem] at hpos
  obtain ⟨p, hp_mem⟩ := hpos
  obtain ⟨hpD₁, hpbox⟩ := Multiset.mem_filter.mp hp_mem
  refine ⟨p, hpD₁, ?_⟩
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_sub_le_iff, abs_sub_le_iff]
  have hp1 : p.1 ∈ allCoords := Multiset.mem_toFinset.mpr
    (Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (Or.inl hpD₁)))))
  have hp2 : p.2 ∈ allCoords := Multiset.mem_toFinset.mpr
    (Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ (Multiset.mem_add.mpr (Or.inl hpD₁)))))
  have hL1 : q.1 - (ε : ℝ) ≤ p.1 := by
    by_contra hlt; push Not at hlt
    have hgap1 := hη_sep (q.1 - ε) (by simp [centers]) p.1 hp1 hlt.ne'
    rw [abs_of_pos (by linarith)] at hgap1; linarith [hpbox.1]
  have hR1 : p.1 ≤ q.1 + (ε : ℝ) := by
    by_contra hlt; push Not at hlt
    have hgap1 := hη_sep (q.1 + ε) (by simp [centers]) p.1 hp1 hlt.ne
    rw [abs_of_neg (by linarith)] at hgap1; linarith [hpbox.2.1]
  have hL2 : q.2 - (ε : ℝ) ≤ p.2 := by
    by_contra hlt; push Not at hlt
    have hgap2 := hη_sep (q.2 - ε) (by simp [centers]) p.2 hp2 hlt.ne'
    rw [abs_of_pos (by linarith)] at hgap2; linarith [hpbox.2.2.1]
  have hR2 : p.2 ≤ q.2 + (ε : ℝ) := by
    by_contra hlt; push Not at hlt
    have hgap2 := hη_sep (q.2 + ε) (by simp [centers]) p.2 hp2 hlt.ne
    rw [abs_of_neg (by linarith)] at hgap2; linarith [hpbox.2.2.2]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Local Gap-Hypothesis Algebraic Stability**: if `F` and `G` are `ε`-interleaved (`0 < ε`) and
`4ε` is strictly below every finite persistence and every distinct finite-bar separation of
`tameBarcode F`, then
`extendedBottleneckDist (tameBarcode F) (tameBarcode G) ≤ ENNReal.ofReal ε`. -/
theorem extendedBottleneckDist_tameBarcode_le_of_gap
    {F G : ℝ ⥤ ModuleCat.{u} K}
    (hF : IsFiniteTypePersistenceModule F) (hbF : IsBoundedBelowPersistenceModule F)
    (hG : IsFiniteTypePersistenceModule G) (hbG : IsBoundedBelowPersistenceModule G)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    (I : Interleaving F G (monotone_shift_nonneg Preorder.monotone_realShiftRay ε))
    (hspan : ∀ p ∈ (tameBarcode F hF hbF).toPersistenceDiagram.points, 4 * (ε : ℝ) < p.2 - p.1)
    (hsep : ∀ p ∈ (tameBarcode F hF hbF).toPersistenceDiagram.points,
      ∀ q ∈ (tameBarcode F hF hbF).toPersistenceDiagram.points, p ≠ q →
        4 * (ε : ℝ) < dist p q) :
    AlgebraicTopology.extendedBottleneckDist
        (tameBarcode F hF hbF) (tameBarcode G hG hbG) ≤ ENNReal.ofReal (ε : ℝ) := by
  classical
  let D₁ := tameBarcode F hF hbF
  let D₂ := tameBarcode G hG hbG
  let P₁ := D₁.toPersistenceDiagram
  let P₂ := D₂.toPersistenceDiagram
  have hp_fin : ∀ p, p ∈ P₁.points ↔ p ∈ D₁.finitePoints := fun p ↦ by
    rw [AlgebraicTopology.ExtendedPersistenceDiagram.toPersistenceDiagram_points]
  have hq_fin : ∀ q, q ∈ P₂.points ↔ q ∈ D₂.finitePoints := fun q ↦ by
    rw [AlgebraicTopology.ExtendedPersistenceDiagram.toPersistenceDiagram_points]
  obtain ⟨hcard, hσ_ess⟩ :=
    extendedBottleneckDist_tameBarcode_le_of_interleaving_essential hF hbF hG hbG I
  refine (AlgebraicTopology.extendedBottleneckDist_le_ofReal_iff ε.coe_nonneg).mpr
    ⟨hcard, ?_, Equiv.refl _, hσ_ess⟩
  let fiber₁ : ℝ × ℝ → Finset (Fin P₁.card) := fun p ↦
    Finset.univ.filter fun i ↦ P₁.toFamily i = p
  let fiber₂ : ℝ × ℝ → Finset (Fin P₂.card) := fun p ↦
    Finset.univ.filter fun j ↦ dist p (P₂.toFamily j) ≤ (ε : ℝ)
  have hcard_eq : ∀ p ∈ P₁.points, (fiber₁ p).card = (fiber₂ p).card := fun p hp ↦ by
    have hc1 : (fiber₁ p).card = Multiset.count p D₁.finitePoints := by
      rw [← AlgebraicTopology.ExtendedPersistenceDiagram.toPersistenceDiagram_points,
        ← P₁.multiset_map_toFamily, Multiset.count_map]
      simp only [fiber₁, Finset.card_def, Finset.filter_val]
      have heq : (fun i ↦ P₁.toFamily i = p) = (fun a ↦ p = P₁.toFamily a) :=
        funext fun _ ↦ propext eq_comm
      simp only [heq]
    have hc2 : (fiber₂ p).card = (D₂.finitePoints.filter fun q ↦ dist p q ≤ (ε : ℝ)).card := by
      rw [← AlgebraicTopology.ExtendedPersistenceDiagram.toPersistenceDiagram_points,
        ← P₂.multiset_map_toFamily, Multiset.filter_map, Multiset.card_map]
      simp only [fiber₂, Finset.card_def, Finset.filter_val]
      congr 2
    rw [hc1, hc2]
    refine le_antisymm ?_ ?_
    · exact count_le_filter_dist_of_span hF hbF hG hbG hε I ((hp_fin p).mp hp)
        (by linarith [hspan p hp, ε.coe_nonneg])
    · exact filter_dist_le_count_of_gap hF hbF hG hbG hε I ((hp_fin p).mp hp)
        (hspan p hp) fun q hq hqp ↦ hsep p hp q ((hp_fin q).mpr hq) hqp.symm
  let equiv_p : ∀ p : ℝ × ℝ, p ∈ P₁.points → fiber₁ p ≃ fiber₂ p := fun p hp ↦
    Finset.equivOfCardEq (hcard_eq p hp)
  let f : Fin P₁.card → Fin P₂.card := fun i ↦
    (equiv_p (P₁.toFamily i) (P₁.toFamily_mem i)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1
  have hf_mem : ∀ i : Fin P₁.card, dist (P₁.toFamily i) (P₂.toFamily (f i)) ≤ (ε : ℝ) := fun i ↦
    (Finset.mem_filter.mp (equiv_p (P₁.toFamily i) (P₁.toFamily_mem i)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2).2
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have h1 := hf_mem i₁
    have h2 : dist (P₁.toFamily i₂) (P₂.toFamily (f i₁)) ≤ (ε : ℝ) := heq ▸ hf_mem i₂
    have hpeq : P₁.toFamily i₁ = P₁.toFamily i₂ := by
      by_contra hne
      have h4 := hsep _ (P₁.toFamily_mem i₁) _ (P₁.toFamily_mem i₂) hne
      have htri : dist (P₁.toFamily i₁) (P₁.toFamily i₂) ≤
          dist (P₁.toFamily i₁) (P₂.toFamily (f i₁)) +
          dist (P₁.toFamily i₂) (P₂.toFamily (f i₁)) := dist_triangle_right _ _ _
      linarith
    have hsub : equiv_p (P₁.toFamily i₁) (P₁.toFamily_mem i₁)
        ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ =
      equiv_p (P₁.toFamily i₁) (P₁.toFamily_mem i₁)
        ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpeq.symm⟩⟩ := by
      apply Subtype.ext
      have hcongr : ∀ {p₁ p₂ : ℝ × ℝ} (hpq : p₁ = p₂) (h1 : p₁ ∈ P₁.points) (h2 : p₂ ∈ P₁.points)
          (x : fiber₁ p₁) (y : fiber₁ p₂), x.1 = y.1 →
          (equiv_p p₁ h1 x).1 = (equiv_p p₂ h2 y).1 := by
        rintro p₁ _ rfl h1 h2 x y hxy
        have : x = y := Subtype.ext hxy
        subst this
        rfl
      calc (equiv_p (P₁.toFamily i₁) (P₁.toFamily_mem i₁)
            ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1
          = (equiv_p (P₁.toFamily i₂) (P₁.toFamily_mem i₂)
              ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 := heq
        _ = (equiv_p (P₁.toFamily i₁) (P₁.toFamily_mem i₁)
              ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpeq.symm⟩⟩).1 :=
            hcongr hpeq.symm (P₁.toFamily_mem i₂) (P₁.toFamily_mem i₁) _ _ rfl
    exact congrArg Subtype.val ((equiv_p (P₁.toFamily i₁) (P₁.toFamily_mem i₁)).injective hsub)
  let m : Fin P₁.card ≃. Fin P₂.card :=
    { toFun := fun i ↦ some (f i)
      invFun := fun j ↦ if h : ∃ i, f i = j then some h.choose else none
      inv := fun i j ↦ by
        constructor
        · intro h
          split_ifs at h with hex
          rw [Option.some.injEq] at h
          rw [← h, Option.some.injEq]
          exact hex.choose_spec
        · intro h
          rw [Option.some.injEq] at h
          subst h
          have hex : ∃ k, f k = f i := ⟨i, rfl⟩
          rw [dite_eq_left hex, Option.some.injEq]
          exact hf_inj hex.choose_spec }
  refine (PaperLib.AlgebraicTopology.bottleneckDist_le_iff P₁ P₂ (ε : ℝ)).mpr ⟨m, ?_⟩
  rw [PaperLib.AlgebraicTopology.bottleneckMatchingCost_le_iff]
  refine ⟨ε.coe_nonneg, fun i j hij ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have hfj : f i = j := Option.some.inj hij
    subst hfj; exact hf_mem i
  · exact absurd hi (by simp [m])
  · have hno : ¬ ∃ i : Fin P₁.card, f i = j := by
      intro ⟨i, hi⟩
      have hj' : m.symm j = some i := (m.eq_some_iff).mpr (congrArg some hi)
      rw [hj] at hj'; simp at hj'
    have hno_dist : ∀ p ∈ P₁.points, ¬ dist p (P₂.toFamily j) ≤ (ε : ℝ) := by
      intro p hp hdist
      let y : fiber₂ p := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩⟩
      let x := (equiv_p p hp).symm y
      have hpx : P₁.toFamily x.1 = p := (Finset.mem_filter.mp x.2).2
      have hfx : f x.1 = j := by
        have hcongr : ∀ {p₁ p₂ : ℝ × ℝ} (hpq : p₁ = p₂) (h1 : p₁ ∈ P₁.points) (h2 : p₂ ∈ P₁.points)
            (u : fiber₁ p₁) (v : fiber₁ p₂), u.1 = v.1 →
            (equiv_p p₁ h1 u).1 = (equiv_p p₂ h2 v).1 := by
          rintro p₁ _ rfl h1 h2 u v huv
          have : u = v := Subtype.ext huv
          subst this; rfl
        have heq1 := hcongr hpx (P₁.toFamily_mem x.1) hp
          ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ x rfl
        change (equiv_p (P₁.toFamily x.1) (P₁.toFamily_mem x.1) _).1 = j
        rw [heq1]
        exact congrArg Subtype.val ((equiv_p p hp).apply_symm_apply y)
      exact hno ⟨x.1, hfx⟩
    have hle2 : (P₂.toFamily j).2 - (P₂.toFamily j).1 ≤ 2 * (ε : ℝ) := by
      by_contra hgt; push Not at hgt
      obtain ⟨p, hpD₁, hpd⟩ := exists_near_of_gt_two_mul hF hbF hG hbG I
        ((hq_fin (P₂.toFamily j)).mp (P₂.toFamily_mem j)) hgt
      exact hno_dist p ((hp_fin p).mpr hpD₁) hpd
    rw [AlgebraicTopology.dist_diagonalProj,
      abs_of_pos (sub_pos.mpr (P₂.toFamily_fst_lt_snd j))]
    linarith

end EssentialAndLocalMatching

section MainTheorem

private lemma local_gap_bound (D : AlgebraicTopology.ExtendedPersistenceDiagram) :
    ∃ γ : ℝ, 0 < γ ∧
      (∀ p ∈ D.toPersistenceDiagram.points, 4 * γ < p.2 - p.1) ∧
      (∀ p ∈ D.toPersistenceDiagram.points, ∀ q ∈ D.toPersistenceDiagram.points,
        p ≠ q → 4 * γ < dist p q) := by
  classical
  let P := D.toPersistenceDiagram.points.toFinset
  let s₁ : Finset ℝ := P.image fun p ↦ p.2 - p.1
  let s₂ : Finset ℝ := ((P ×ˢ P).filter fun x ↦ x.1 ≠ x.2).image fun x ↦ dist x.1 x.2
  let gaps : Finset ℝ := insert 1 (s₁ ∪ s₂)
  have hne : gaps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hpos : 0 < gaps.min' hne := by
    have hm := gaps.min'_mem hne
    rcases Finset.mem_insert.mp hm with heq | hmem
    · rw [heq]; exact zero_lt_one
    · rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp h1
        rw [← hp_eq]
        exact sub_pos.mpr (D.toPersistenceDiagram.lt_of_mem p (Multiset.mem_toFinset.mp hp))
      · obtain ⟨x, hx, hx_eq⟩ := Finset.mem_image.mp h2
        rw [← hx_eq]
        exact dist_pos.mpr (Finset.mem_filter.mp hx).2
  refine ⟨gaps.min' hne / 5, by positivity, fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
  · have hm : p.2 - p.1 ∈ gaps := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨p, Multiset.mem_toFinset.mpr hp, rfl⟩))
    have hle := gaps.min'_le _ hm
    linarith
  · have hm : dist p q ∈ gaps := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Multiset.mem_toFinset.mpr hp, Multiset.mem_toFinset.mpr hq⟩, hpq⟩, rfl⟩))
    have hle := gaps.min'_le _ hm
    linarith

private noncomputable def realShiftInterleavingCast {K : Type u} [Field K]
    {F G : ℝ ⥤ ModuleCat.{u} K}
    {r : ℝ} (hr : 0 ≤ r) (I : Interleaving F G hr) :
    Interleaving F G (monotone_shift_nonneg Preorder.monotone_realShiftRay ⟨r, hr⟩) := by
  have helper : ∀ (x : ℝ) (hx : 0 ≤ x), x = r → Interleaving F G hx := by
    rintro x hx rfl
    exact I
  exact helper _ _ (Preorder.realShiftRay_apply ⟨r, hr⟩)

/-- **Algebraic Stability Theorem for Bounded-Below Tame Persistence Modules**
(Chazal, de Silva, Glisse, and Oudot 2016, Theorem 4.11; Bubenik and Scott 2014, Theorem 4.16;
Bauer and Lesnick 2015, Theorem 6.4): for bounded-below finite-type persistence modules
`M, N : ℝ ⥤ ModuleCat.{u} K` over any field `K`, the extended bottleneck distance between their
barcodes is bounded above by their interleaving distance. -/
theorem algebraicStability_tameBarcode_le_realInterleavingDist (K : Type u) [Field K]
    {M N : ℝ ⥤ ModuleCat.{u} K}
    (hM : IsFiniteTypePersistenceModule M) (hbM : IsBoundedBelowPersistenceModule M)
    (hN : IsFiniteTypePersistenceModule N) (hbN : IsBoundedBelowPersistenceModule N) :
    AlgebraicTopology.extendedBottleneckDist
        (tameBarcode M hM hbM) (tameBarcode N hN hbN) ≤
      realInterleavingDist M N := by
  rw [realInterleavingDist_def, interleavingDist_def, le_sInf_iff]
  rintro _ ⟨δ, ⟨I⟩, rfl⟩
  dsimp only
  rw [← ENNReal.ofReal_coe_nnreal]
  rcases eq_or_lt_of_le δ.coe_nonneg with h0 | hd_pos
  · have hδ0 : δ = 0 := NNReal.coe_eq_zero.mp h0.symm
    subst hδ0
    have helper0 : ∀ (x : ℝ) (hx : 0 ≤ x), x = 0 →
        Interleaving M N hx → Interleaving M N (le_refl (0 : ℝ)) := by
      rintro x hx rfl J
      exact J
    let I0 : Interleaving M N (le_refl (0 : ℝ)) := helper0 _ _ (Preorder.realShiftRay_apply 0) I
    rw [tameBarcode_congr_of_iso I0.toIso hM hbM hN hbN,
      AlgebraicTopology.extendedBottleneckDist_self]
    exact bot_le
  · let d : ℝ := (δ : ℝ)
    let H (u : ℝ) (hu0 : 0 ≤ u) (hud : u ≤ d) : ℝ ⥤ ModuleCat.{u} K :=
      interleavingInterpolation I hu0 (by simpa only [Preorder.realShiftRay_apply] using hud)
    have hFT_H (u : ℝ) (hu0 : 0 ≤ u) (hud : u ≤ d) :
        IsFiniteTypePersistenceModule (H u hu0 hud) :=
      isFiniteTypePersistenceModule_interleavingInterpolation I hM hN hu0 _
    have hb_H (u : ℝ) (hu0 : 0 ≤ u) (hud : u ≤ d) :
        IsBoundedBelowPersistenceModule (H u hu0 hud) :=
      isBoundedBelowPersistenceModule_interleavingInterpolation I hbM hbN hu0 _
    let D (u : ℝ) : AlgebraicTopology.ExtendedPersistenceDiagram :=
      if h : 0 ≤ u ∧ u ≤ d then tameBarcode (H u h.1 h.2) (hFT_H u h.1 h.2) (hb_H u h.1 h.2)
      else 0
    have hD0 : D 0 = tameBarcode M hM hbM := by
      have h0d : 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ d := ⟨le_rfl, δ.coe_nonneg⟩
      dsimp only [D]
      rw [dite_eq_left h0d]
      exact (tameBarcode_congr_of_iso (interleavingInterpolationZeroIso I) hM hbM
        (hFT_H 0 h0d.1 h0d.2) (hb_H 0 h0d.1 h0d.2)).symm
    have hDd : D d = tameBarcode N hN hbN := by
      have hdd : 0 ≤ d ∧ d ≤ d := ⟨δ.coe_nonneg, le_rfl⟩
      dsimp only [D]
      rw [dite_eq_left hdd]
      exact (tameBarcode_congr_of_iso (interleavingInterpolationEndIso I) hN hbN
        (hFT_H d hdd.1 hdd.2) (hb_H d hdd.1 hdd.2)).symm
    have hlocal : ∀ u₀ ∈ Set.Icc 0 d, ∃ γ : ℝ, 0 < γ ∧
        ∀ v ∈ Set.Icc 0 d, |v - u₀| ≤ γ →
          AlgebraicTopology.extendedBottleneckDist (D u₀) (D v) ≤ ENNReal.ofReal |v - u₀| := by
      intro u₀ hu₀
      obtain ⟨γ, hγ_pos, hspan, hsep⟩ := local_gap_bound (D u₀)
      refine ⟨γ, hγ_pos, fun v hv hdist ↦ ?_⟩
      rcases eq_or_ne v u₀ with rfl | hne
      · simp
      · have hpos : 0 < |v - u₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have hD_u₀ : D u₀ = tameBarcode (H u₀ hu₀.1 hu₀.2)
            (hFT_H u₀ hu₀.1 hu₀.2) (hb_H u₀ hu₀.1 hu₀.2) := by
          dsimp only [D]
          exact dite_eq_left (And.intro hu₀.1 hu₀.2)
        have hD_v : D v = tameBarcode (H v hv.1 hv.2)
            (hFT_H v hv.1 hv.2) (hb_H v hv.1 hv.2) := by
          dsimp only [D]
          exact dite_eq_left (And.intro hv.1 hv.2)
        rw [hD_u₀, hD_v]
        rcases le_total u₀ v with huv | hvu
        · let ε : ℝ≥0 := ⟨v - u₀, sub_nonneg.mpr huv⟩
          have hε_eq : (ε : ℝ) = |v - u₀| := (abs_of_nonneg (sub_nonneg.mpr huv)).symm
          have hI : Interleaving (H u₀ hu₀.1 hu₀.2) (H v hv.1 hv.2)
              (monotone_shift_nonneg Preorder.monotone_realShiftRay ε) :=
            realShiftInterleavingCast (sub_nonneg.mpr huv)
              (interleavingInterpolationInterleaving I hu₀.1
                (by simpa only [Preorder.realShiftRay_apply] using hv.2) huv)
          have hε_pos : 0 < (ε : ℝ) := hε_eq.symm ▸ hpos
          rw [← hε_eq]
          refine extendedBottleneckDist_tameBarcode_le_of_gap
            (hFT_H u₀ hu₀.1 hu₀.2) (hb_H u₀ hu₀.1 hu₀.2)
            (hFT_H v hv.1 hv.2) (hb_H v hv.1 hv.2) hε_pos hI ?_ ?_
          · intro p hp
            rw [← hD_u₀] at hp; linarith [hspan p hp, hdist, hε_eq]
          · intro p hp q hq hpq
            rw [← hD_u₀] at hp hq; linarith [hsep p hp q hq hpq, hdist, hε_eq]
        · let ε : ℝ≥0 := ⟨u₀ - v, sub_nonneg.mpr hvu⟩
          have hε_eq : (ε : ℝ) = |v - u₀| := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvu)]; rfl
          have hI : Interleaving (H u₀ hu₀.1 hu₀.2) (H v hv.1 hv.2)
              (monotone_shift_nonneg Preorder.monotone_realShiftRay ε) :=
            realShiftInterleavingCast (sub_nonneg.mpr hvu)
              (interleavingInterpolationInterleaving I hv.1
                (by simpa only [Preorder.realShiftRay_apply] using hu₀.2) hvu).symm
          have hε_pos : 0 < (ε : ℝ) := hε_eq.symm ▸ hpos
          rw [← hε_eq]
          refine extendedBottleneckDist_tameBarcode_le_of_gap
            (hFT_H u₀ hu₀.1 hu₀.2) (hb_H u₀ hu₀.1 hu₀.2)
            (hFT_H v hv.1 hv.2) (hb_H v hv.1 hv.2) hε_pos hI ?_ ?_
          · intro p hp
            rw [← hD_u₀] at hp; linarith [hspan p hp, hdist, hε_eq]
          · intro p hp q hq hpq
            rw [← hD_u₀] at hp hq; linarith [hsep p hp q hq hpq, hdist, hε_eq]
    let A : Set ℝ :=
      {u : ℝ | u ∈ Set.Icc 0 d ∧
        AlgebraicTopology.extendedBottleneckDist (D 0) (D u) ≤ ENNReal.ofReal u}
    have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, δ.coe_nonneg⟩, by simp⟩
    have hbddA : BddAbove A := ⟨d, fun u hu ↦ hu.1.2⟩
    let u₀ : ℝ := sSup A
    have hu₀_mem : u₀ ∈ Set.Icc 0 d := ⟨le_csSup hbddA h0A, csSup_le ⟨0, h0A⟩ fun u hu ↦ hu.1.2⟩
    obtain ⟨γ, hγ_pos, hγ⟩ := hlocal u₀ hu₀_mem
    have hu₀A : u₀ ∈ A := by
      refine ⟨hu₀_mem, ?_⟩
      rcases eq_or_lt_of_le hu₀_mem.1 with hu0 | hu0_pos
      · rw [← hu0]; simp
      · obtain ⟨u₁, hu₁A, hu₁_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩
          (show u₀ - γ < u₀ by linarith)
        have hu₁_le : u₁ ≤ u₀ := le_csSup hbddA hu₁A
        have hstep := hγ u₁ hu₁A.1 (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hstep
        calc AlgebraicTopology.extendedBottleneckDist (D 0) (D u₀)
            ≤ AlgebraicTopology.extendedBottleneckDist (D 0) (D u₁) +
                AlgebraicTopology.extendedBottleneckDist (D u₁) (D u₀) :=
              AlgebraicTopology.extendedBottleneckDist_triangle _ _ _
          _ = AlgebraicTopology.extendedBottleneckDist (D 0) (D u₁) +
                AlgebraicTopology.extendedBottleneckDist (D u₀) (D u₁) := by
              rw [AlgebraicTopology.extendedBottleneckDist_comm (D u₀) (D u₁)]
          _ ≤ ENNReal.ofReal u₁ + ENNReal.ofReal (u₀ - u₁) := add_le_add hu₁A.2 hstep
          _ = ENNReal.ofReal u₀ := by
              rw [← ENNReal.ofReal_add hu₁A.1.1 (sub_nonneg.mpr hu₁_le), add_sub_cancel]
    have hu₀_eq_d : u₀ = d := by
      by_contra hne
      have hlt : u₀ < d := lt_of_le_of_ne hu₀_mem.2 hne
      let v := min d (u₀ + γ)
      have hv_gt : u₀ < v := lt_min hlt (by linarith)
      have hv_mem : v ∈ Set.Icc 0 d := ⟨hu₀_mem.1.trans hv_gt.le, min_le_left _ _⟩
      have hstep := hγ v hv_mem
        (by rw [abs_of_nonneg (by linarith)]; linarith [min_le_right d (u₀ + γ)])
      rw [abs_of_nonneg (by linarith)] at hstep
      have hvA : v ∈ A := ⟨hv_mem, by
        calc AlgebraicTopology.extendedBottleneckDist (D 0) (D v)
            ≤ AlgebraicTopology.extendedBottleneckDist (D 0) (D u₀) +
                AlgebraicTopology.extendedBottleneckDist (D u₀) (D v) :=
              AlgebraicTopology.extendedBottleneckDist_triangle _ _ _
          _ ≤ ENNReal.ofReal u₀ + ENNReal.ofReal (v - u₀) := add_le_add hu₀A.2 hstep
          _ = ENNReal.ofReal v := by
              rw [← ENNReal.ofReal_add hu₀_mem.1 (sub_nonneg.mpr hv_gt.le), add_sub_cancel]⟩
      exact not_le_of_gt hv_gt (le_csSup hbddA hvA)
    have hdA : d ∈ A := hu₀_eq_d ▸ hu₀A
    rw [← hD0, ← hDd]
    exact hdA.2

end MainTheorem

end CategoryTheory
