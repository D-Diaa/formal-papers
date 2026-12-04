module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.HighestWeightFiber
public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.TripleBondBraid
public import TauCeti.Algebra.Lie.Presentation.Serre.DoubleBond
public import TauCeti.Algebra.Lie.Presentation.Serre.SingleBond

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# UEA Degree Shifts, Rank-Two Fibers, and Rational Coxeter Braid Relations on `hwtSpace A`

For a generalized Cartan matrix `A : Matrix B B ℤ` (`A i i = 2`, `A i j ≤ 0` for `i ≠ j`,
`A i j = 0 ↔ A j i = 0`) on an index type `B : Type`, this module establishes:

1. Compatibility of `hwtRep` with the root-lattice grading `serreUEADeg A` on
   `UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)` and `hwtDeg A` on `hwtSpace A`.
2. Four-case rank-two weight bounds at every finite Cartan bond `A i j * A j i ∈ {0, 1, 2, 3}`,
   finite-dimensionality of `hwtRankTwoFiber A i j μ₀`, and global nilpotence of its four
   restricted root operators.
3. The length-two, length-three, length-four, and length-six Coxeter braid relations for
   `hwtWeylOp` on `hwtSpace A`.

## Main declarations

* `AlgebraicGeometry.Parahoric.hwtRep_apply_mem_hwtDeg_of_mem_serreUEADeg`,
  `AlgebraicGeometry.Parahoric.hwtRep_apply_eq_zero_of_mem_serreUEADeg`,
  `AlgebraicGeometry.Parahoric.hwtRep_apply_mem_hwtDeg_of_mem_serreUEADeg_nat`,
  `AlgebraicGeometry.Parahoric.hwtRep_apply_eq_zero_of_mem_serreUEADeg_nat`: degree-shift
  compatibility of `hwtRep`.
* `AlgebraicGeometry.Parahoric.exists_rankTwo_weight_bound`: uniform rank-two weight bound at
  every finite Cartan bond `A i j * A j i ≤ 3`.
* `AlgebraicGeometry.Parahoric.hwtRankTwoFiber`,
  `AlgebraicGeometry.Parahoric.hwtDeg_le_hwtRankTwoFiber`,
  `AlgebraicGeometry.Parahoric.finite_hwtRankTwoFiber`: finite-dimensional rank-two fibers.
* `AlgebraicGeometry.Parahoric.hwtWeylOp_braid_two`,
  `AlgebraicGeometry.Parahoric.hwtWeylOp_braid_three`,
  `AlgebraicGeometry.Parahoric.hwtWeylOp_braid_four`,
  `AlgebraicGeometry.Parahoric.hwtWeylOp_braid_six`: Coxeter braid relations on `hwtSpace A`.

## Source correspondence

Under standard Lean axioms, representation-theoretic infrastructure supporting
`PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormality`
(`\label{subsec:pf-schubert-normality}`).
-/

public section

namespace AlgebraicGeometry.Parahoric

open TauCeti PaperLib.LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. UEA Degree-Shift Compatibility -/

section DegreeShift

variable {B : Type} (A : Matrix B B ℤ)

private theorem natToIntRootDeg_sub_single_eq (i : B) {β : B →₀ ℕ} (hβ : 0 < β i) :
    natToIntRootDeg (β - Finsupp.single i 1) = natToIntRootDeg β - Finsupp.single i 1 := by
  classical
  ext r
  by_cases hri : r = i
  · subst hri
    simp only [natToIntRootDeg_apply, Finsupp.tsub_apply, Finsupp.sub_apply, Finsupp.single_eq_same]
    omega
  · simp [hri]

private def IsDegShift (η : B →₀ ℤ) (f : Module.End ℚ (hwtSpace A (fun _ ↦ 1))) : Prop :=
  (∀ (β δ : B →₀ ℕ), natToIntRootDeg δ = natToIntRootDeg β - η →
      ∀ v ∈ hwtDeg A (fun _ ↦ 1) β, f v ∈ hwtDeg A (fun _ ↦ 1) δ) ∧
    (∀ (β : B →₀ ℕ), (∃ r : B, (β r : ℤ) - η r < 0) →
      ∀ v ∈ hwtDeg A (fun _ ↦ 1) β, f v = 0)

private theorem isDegShift_zero (η : B →₀ ℤ) : IsDegShift A η 0 :=
  ⟨fun _ _ _ _ _ ↦ zero_mem _, fun _ _ _ _ ↦ rfl⟩

private theorem isDegShift_one : IsDegShift A 0 1 := by
  refine ⟨fun β δ hδ v hv ↦ ?_, fun β ⟨r, hr⟩ _ _ ↦ ?_⟩
  · have hEq : δ = β := natToIntRootDeg_injective (by simpa using hδ)
    subst hEq; exact hv
  · simp only [Finsupp.coe_zero, Pi.zero_apply, sub_zero] at hr; omega

private theorem isDegShift_add {η : B →₀ ℤ} {f g : Module.End ℚ (hwtSpace A (fun _ ↦ 1))}
    (hf : IsDegShift A η f) (hg : IsDegShift A η g) : IsDegShift A η (f + g) :=
  ⟨fun β δ hδ v hv ↦ add_mem (hf.1 β δ hδ v hv) (hg.1 β δ hδ v hv),
   fun β hneg v hv ↦ by simp [hf.2 β hneg v hv, hg.2 β hneg v hv]⟩

private theorem isDegShift_smul {η : B →₀ ℤ} {f : Module.End ℚ (hwtSpace A (fun _ ↦ 1))}
    (c : ℚ) (hf : IsDegShift A η f) : IsDegShift A η (c • f) :=
  ⟨fun β δ hδ v hv ↦ Submodule.smul_mem _ c (hf.1 β δ hδ v hv),
   fun β hneg v hv ↦ by simp [hf.2 β hneg v hv]⟩

private theorem isDegShift_neg {η : B →₀ ℤ} {f : Module.End ℚ (hwtSpace A (fun _ ↦ 1))}
    (hf : IsDegShift A η f) : IsDegShift A η (-f) := by
  simpa using isDegShift_smul A (-1 : ℚ) hf

private theorem isDegShift_mul {η₁ η₂ : B →₀ ℤ} {f g : Module.End ℚ (hwtSpace A (fun _ ↦ 1))}
    (hf : IsDegShift A η₁ f) (hg : IsDegShift A η₂ g) : IsDegShift A (η₁ + η₂) (f * g) := by
  refine ⟨fun β δ hδ v hv ↦ ?_, fun β hneg v hv ↦ ?_⟩
  · by_cases h2 : ∀ r : B, 0 ≤ (β r : ℤ) - η₂ r
    · let δ₂ : B →₀ ℕ := (natToIntRootDeg β - η₂).mapRange Int.toNat rfl
      have hδ₂ : natToIntRootDeg δ₂ = natToIntRootDeg β - η₂ := by
        ext r; simp only [δ₂, natToIntRootDeg_apply, Finsupp.mapRange_apply, Finsupp.sub_apply]
        exact Int.toNat_of_nonneg (h2 r)
      have hδ₁ : natToIntRootDeg δ = natToIntRootDeg δ₂ - η₁ := by
        rw [hδ, hδ₂]; ext r; simp only [Finsupp.sub_apply, Finsupp.add_apply]; ring
      exact hf.1 δ₂ δ hδ₁ _ (hg.1 β δ₂ hδ₂ v hv)
    · push Not at h2
      rw [mul_apply_eq_comp, hg.2 β h2 v hv, map_zero]; exact zero_mem _
  · by_cases h2 : ∀ r : B, 0 ≤ (β r : ℤ) - η₂ r
    · let δ₂ : B →₀ ℕ := (natToIntRootDeg β - η₂).mapRange Int.toNat rfl
      have hδ₂ : natToIntRootDeg δ₂ = natToIntRootDeg β - η₂ := by
        ext r; simp only [δ₂, natToIntRootDeg_apply, Finsupp.mapRange_apply, Finsupp.sub_apply]
        exact Int.toNat_of_nonneg (h2 r)
      obtain ⟨r, hr⟩ := hneg
      have hr' : (δ₂ r : ℤ) - η₁ r < 0 := by
        have hEq := DFunLike.congr_fun hδ₂ r
        simp only [natToIntRootDeg_apply, Finsupp.sub_apply] at hEq
        simp only [Finsupp.add_apply] at hr; omega
      exact hf.2 δ₂ ⟨r, hr'⟩ _ (hg.1 β δ₂ hδ₂ v hv)
    · push Not at h2; rw [mul_apply_eq_comp, hg.2 β h2 v hv, map_zero]

private theorem isDegShift_lie {η₁ η₂ : B →₀ ℤ} {f g : Module.End ℚ (hwtSpace A (fun _ ↦ 1))}
    (hf : IsDegShift A η₁ f) (hg : IsDegShift A η₂ g) : IsDegShift A (η₁ + η₂) ⁅f, g⁆ := by
  change IsDegShift A (η₁ + η₂) (f * g - g * f)
  rw [sub_eq_add_neg]
  refine isDegShift_add A (isDegShift_mul A hf hg) ?_
  rw [add_comm η₁ η₂]
  exact isDegShift_neg A (isDegShift_mul A hg hf)

private theorem isDegShift_hwtH (i : B) : IsDegShift A 0 (hwtH A (fun _ ↦ 1) i) := by
  refine ⟨fun β δ hδ v hv ↦ ?_, fun β ⟨r, hr⟩ _ _ ↦ ?_⟩
  · have hEq : δ = β := natToIntRootDeg_injective (by simpa using hδ)
    subst hEq; rw [hwtH_apply_of_mem_hwtDeg_weight A i hv]; exact Submodule.smul_mem _ _ hv
  · simp only [Finsupp.coe_zero, Pi.zero_apply, sub_zero] at hr; omega

private theorem isDegShift_hwtE
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) :
    IsDegShift A (Finsupp.single i 1) (hwtE A (fun _ ↦ 1) hdiag hoff hsymm i) := by
  classical
  refine ⟨fun β δ hδ v hv ↦ ?_, fun β ⟨r, hr⟩ v hv ↦ ?_⟩
  · have hpos : 0 < β i := by
      have hi := DFunLike.congr_fun hδ i
      simp only [natToIntRootDeg_apply, Finsupp.sub_apply, Finsupp.single_eq_same] at hi; omega
    have hEq : δ = β - Finsupp.single i 1 :=
      natToIntRootDeg_injective (hδ.trans (natToIntRootDeg_sub_single_eq i hpos).symm)
    subst hEq; exact hwtE_apply_mem_hwtDeg A (fun _ ↦ 1) hdiag hoff hsymm i hv
  · by_cases hri : r = i
    · subst hri; simp only [Finsupp.single_eq_same] at hr
      exact hwtE_apply_eq_zero_of_mem_hwtDeg A (fun _ ↦ 1) hdiag hoff hsymm r (by omega) hv
    · simp only [Finsupp.single_eq_of_ne hri, sub_zero] at hr; omega

private theorem isDegShift_hwtF (i : B) :
    IsDegShift A (-Finsupp.single i 1) (hwtF A (fun _ ↦ 1) i) := by
  classical
  refine ⟨fun β δ hδ v hv ↦ ?_, fun β ⟨r, hr⟩ _ _ ↦ ?_⟩
  · have hEq : δ = β + Finsupp.single i 1 := by
      apply natToIntRootDeg_injective
      rw [hδ, natToIntRootDeg_add, natToIntRootDeg_single, Nat.cast_one, sub_neg_eq_add]
    subst hEq; exact hwtF_apply_mem_hwtDeg A (fun _ ↦ 1) i hv
  · simp only [Finsupp.neg_apply, sub_neg_eq_add] at hr
    by_cases hri : r = i
    · subst hri; simp only [Finsupp.single_eq_same] at hr; omega
    · simp only [Finsupp.single_eq_of_ne hri, add_zero] at hr; omega

variable [DecidableEq B]
  (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
  (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)

private theorem isDegShift_hwtRep_ι_of_mem_serreLieDeg {γ : B →₀ ℤ}
    {x : Matrix.ToLieAlgebra ℚ A} (hx : x ∈ serreLieDeg A γ) :
    IsDegShift A γ (hwtRep A hdiag hoff hsymm (UniversalEnvelopingAlgebra.ι ℚ x)) := by
  classical
  let ρL : Matrix.ToLieAlgebra ℚ A →ₗ⁅ℚ⁆ Module.End ℚ (hwtSpace A (fun _ ↦ 1)) :=
    { toFun := fun z ↦ hwtRep A hdiag hoff hsymm (UniversalEnvelopingAlgebra.ι ℚ z)
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp
      map_lie' := fun {a b} ↦ by
        rw [LieHom.map_lie]
        change hwtRep A hdiag hoff hsymm
            (UniversalEnvelopingAlgebra.ι ℚ a * UniversalEnvelopingAlgebra.ι ℚ b -
              UniversalEnvelopingAlgebra.ι ℚ b * UniversalEnvelopingAlgebra.ι ℚ a) = _
        rw [map_sub, map_mul, map_mul]; rfl }
  let S : LieSubalgebra ℚ (Matrix.ToLieAlgebra ℚ A) :=
    { carrier := {x | ∀ δ : B →₀ ℤ,
        IsDegShift A δ (ρL (DirectSum.decompose (serreLieDeg A) x δ : Matrix.ToLieAlgebra ℚ A))}
      zero_mem' := fun δ ↦ by simp [isDegShift_zero]
      add_mem' := fun {x y} hx hy δ ↦ by
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]
        exact isDegShift_add A (hx δ) (hy δ)
      smul_mem' := fun c {x} hx δ ↦ by
        rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul, map_smul]
        exact isDegShift_smul A c (hx δ)
      lie_mem' := fun {x y} hx hy δ ↦ by
        have hterm : ∀ γ₁ γ₂ : B →₀ ℤ,
            IsDegShift A δ (ρL (DirectSum.decompose (serreLieDeg A)
              ⁅(DirectSum.decompose (serreLieDeg A) x γ₁ : Matrix.ToLieAlgebra ℚ A),
                (DirectSum.decompose (serreLieDeg A) y γ₂ : Matrix.ToLieAlgebra ℚ A)⁆ δ :
              Matrix.ToLieAlgebra ℚ A)) := fun γ₁ γ₂ ↦ by
          have hbr : ⁅(DirectSum.decompose (serreLieDeg A) x γ₁ : Matrix.ToLieAlgebra ℚ A),
                (DirectSum.decompose (serreLieDeg A) y γ₂ : Matrix.ToLieAlgebra ℚ A)⁆ ∈
              serreLieDeg A (γ₁ + γ₂) :=
            SetLike.GradedBracket.bracket_mem (DirectSum.decompose (serreLieDeg A) x γ₁).property
              (DirectSum.decompose (serreLieDeg A) y γ₂).property
          by_cases hEq : γ₁ + γ₂ = δ
          · subst hEq
            rw [DirectSum.decompose_of_mem_same (serreLieDeg A) hbr, LieHom.map_lie]
            exact isDegShift_lie A (hx γ₁) (hy γ₂)
          · rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) hbr hEq]; simp [isDegShift_zero]
        have hright : ∀ γ₁ (t : Finset (B →₀ ℤ)),
            IsDegShift A δ (ρL (DirectSum.decompose (serreLieDeg A)
              ⁅(DirectSum.decompose (serreLieDeg A) x γ₁ : Matrix.ToLieAlgebra ℚ A),
                ∑ γ₂ ∈ t, (DirectSum.decompose (serreLieDeg A) y γ₂ :
                  Matrix.ToLieAlgebra ℚ A)⁆ δ : Matrix.ToLieAlgebra ℚ A)) := fun γ₁ t ↦ by
          induction t using Finset.induction_on with
          | empty => simp [isDegShift_zero]
          | @insert γ₂ t hγ₂ ih =>
            rw [Finset.sum_insert hγ₂, lie_add, DirectSum.decompose_add, DirectSum.add_apply,
              Submodule.coe_add, map_add]
            exact isDegShift_add A (hterm γ₁ γ₂) ih
        have hleft : ∀ s : Finset (B →₀ ℤ),
            IsDegShift A δ (ρL (DirectSum.decompose (serreLieDeg A)
              ⁅∑ γ₁ ∈ s, (DirectSum.decompose (serreLieDeg A) x γ₁ : Matrix.ToLieAlgebra ℚ A),
                y⁆ δ : Matrix.ToLieAlgebra ℚ A)) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp [isDegShift_zero]
          | @insert γ₁ s hγ₁ ih =>
            rw [Finset.sum_insert hγ₁, add_lie, DirectSum.decompose_add, DirectSum.add_apply,
              Submodule.coe_add, map_add]
            refine isDegShift_add A ?_ ih
            rw [← DirectSum.sum_support_decompose (serreLieDeg A) y]
            exact hright γ₁ _
        rw [← DirectSum.sum_support_decompose (serreLieDeg A) x]
        exact hleft _ }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← TauCeti.lieSpan_serreGenerators_eq_top ℚ A, LieSubalgebra.lieSpan_le]
    rintro z ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) δ
    · by_cases hEq : (0 : B →₀ ℤ) = δ
      · subst hEq
        rw [DirectSum.decompose_of_mem_same (serreLieDeg A) (serreH_mem_serreLieDeg A i)]
        change IsDegShift A 0 (hwtRep A hdiag hoff hsymm
          (UniversalEnvelopingAlgebra.ι ℚ (serreH ℚ A i)))
        rw [hwtRep_ι_serreH]
        exact isDegShift_hwtH A i
      · rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) (serreH_mem_serreLieDeg A i) hEq]
        simp [isDegShift_zero]
    · by_cases hEq : Finsupp.single i (1 : ℤ) = δ
      · subst hEq
        rw [DirectSum.decompose_of_mem_same (serreLieDeg A) (serreE_mem_serreLieDeg A i)]
        change IsDegShift A (Finsupp.single i 1) (hwtRep A hdiag hoff hsymm
          (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)))
        rw [hwtRep_ι_serreE]
        exact isDegShift_hwtE A hdiag hoff hsymm i
      · rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) (serreE_mem_serreLieDeg A i) hEq]
        simp [isDegShift_zero]
    · by_cases hEq : -Finsupp.single i (1 : ℤ) = δ
      · subst hEq
        rw [DirectSum.decompose_of_mem_same (serreLieDeg A) (serreF_mem_serreLieDeg A i)]
        change IsDegShift A (-Finsupp.single i 1) (hwtRep A hdiag hoff hsymm
          (UniversalEnvelopingAlgebra.ι ℚ (serreF ℚ A i)))
        rw [hwtRep_ι_serreF]
        exact isDegShift_hwtF A i
      · rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) (serreF_mem_serreLieDeg A i) hEq]
        simp [isDegShift_zero]
  have hxS : x ∈ S := hS_top.symm ▸ trivial
  have h := hxS γ
  rwa [DirectSum.decompose_of_mem_same (serreLieDeg A) hx] at h

private theorem isDegShift_hwtRep_of_mem_serreUEADeg {η : B →₀ ℤ}
    {u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)} (hu : u ∈ serreUEADeg A η) :
    IsDegShift A η (hwtRep A hdiag hoff hsymm u) := by
  let P : Submodule ℚ (UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)) :=
    { carrier := {a | IsDegShift A η (hwtRep A hdiag hoff hsymm a)}
      zero_mem' := by simp [isDegShift_zero]
      add_mem' := fun ha hb ↦ by
        change IsDegShift A η (hwtRep A hdiag hoff hsymm (_ + _))
        rw [map_add]; exact isDegShift_add A ha hb
      smul_mem' := fun c _ ha ↦ by
        change IsDegShift A η (hwtRep A hdiag hoff hsymm (c • _))
        rw [map_smul]; exact isDegShift_smul A c ha }
  have hle : serreUEADeg A η ≤ P := by
    rw [TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_le_iff]
    intro l hl
    change IsDegShift A η (hwtRep A hdiag hoff hsymm _)
    rw [← hl]
    clear hl hu P η
    induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.prod_nil, map_one]
      exact isDegShift_one A
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul]
      exact isDegShift_mul A
        (isDegShift_hwtRep_ι_of_mem_serreLieDeg A hdiag hoff hsymm a.2.property) ih
  exact hle hu

/-- If `u ∈ serreUEADeg A η`, `v ∈ hwtDeg A β`, and `natToIntRootDeg δ = natToIntRootDeg β - η`,
then `hwtRep ... u v ∈ hwtDeg A δ`. -/
theorem hwtRep_apply_mem_hwtDeg_of_mem_serreUEADeg {η : B →₀ ℤ} {β δ : B →₀ ℕ}
    {u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)} (hu : u ∈ serreUEADeg A η)
    (hδ : natToIntRootDeg δ = natToIntRootDeg β - η) {v : hwtSpace A (fun _ ↦ 1)}
    (hv : v ∈ hwtDeg A (fun _ ↦ 1) β) :
    hwtRep A hdiag hoff hsymm u v ∈ hwtDeg A (fun _ ↦ 1) δ :=
  (isDegShift_hwtRep_of_mem_serreUEADeg A hdiag hoff hsymm hu).1 β δ hδ v hv

/-- If `u ∈ serreUEADeg A η`, `v ∈ hwtDeg A β`, and some coordinate of `β - η` is negative, then
`hwtRep ... u v = 0`. -/
theorem hwtRep_apply_eq_zero_of_mem_serreUEADeg {η : B →₀ ℤ} {β : B →₀ ℕ}
    {u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)} (hu : u ∈ serreUEADeg A η)
    (hneg : ∃ r : B, (β r : ℤ) - η r < 0) {v : hwtSpace A (fun _ ↦ 1)}
    (hv : v ∈ hwtDeg A (fun _ ↦ 1) β) :
    hwtRep A hdiag hoff hsymm u v = 0 :=
  (isDegShift_hwtRep_of_mem_serreUEADeg A hdiag hoff hsymm hu).2 β hneg v hv

/-- If `u ∈ serreUEADeg A (natToIntRootDeg γ)`, `v ∈ hwtDeg A β`, and `γ ≤ β`, then
`hwtRep ... u v ∈ hwtDeg A (β - γ)`. -/
theorem hwtRep_apply_mem_hwtDeg_of_mem_serreUEADeg_nat {γ β : B →₀ ℕ}
    {u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)}
    (hu : u ∈ serreUEADeg A (natToIntRootDeg γ)) (hle : γ ≤ β)
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtDeg A (fun _ ↦ 1) β) :
    hwtRep A hdiag hoff hsymm u v ∈ hwtDeg A (fun _ ↦ 1) (β - γ) := by
  refine hwtRep_apply_mem_hwtDeg_of_mem_serreUEADeg A hdiag hoff hsymm hu ?_ hv
  ext r
  have hr : γ r ≤ β r := hle r
  simp only [natToIntRootDeg_apply, Finsupp.tsub_apply, Finsupp.sub_apply]
  omega

/-- If `u ∈ serreUEADeg A (natToIntRootDeg γ)`, `v ∈ hwtDeg A β`, and `¬ γ ≤ β`, then
`hwtRep ... u v = 0`. -/
theorem hwtRep_apply_eq_zero_of_mem_serreUEADeg_nat {γ β : B →₀ ℕ}
    {u : UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)}
    (hu : u ∈ serreUEADeg A (natToIntRootDeg γ)) (hnot : ¬γ ≤ β)
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtDeg A (fun _ ↦ 1) β) :
    hwtRep A hdiag hoff hsymm u v = 0 := by
  refine hwtRep_apply_eq_zero_of_mem_serreUEADeg A hdiag hoff hsymm hu ?_ hv
  have hex : ∃ r : B, ¬γ r ≤ β r := by
    by_contra h; push Not at h; exact hnot h
  obtain ⟨r, hr⟩ := hex
  exact ⟨r, by rw [natToIntRootDeg_apply]; omega⟩

end DegreeShift

/-! ### 2. Rank-Two Weight Bounds, Finite-Dimensionality, and Coxeter Braid Relations -/

section RankTwoBraid

variable {B : Type} (A : Matrix B B ℤ)
  (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
  (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)

private noncomputable def rankTwoConst [DecidableEq B] (i j : B) (γ : B →₀ ℕ) : ℤ :=
  1 - ∑ r ∈ (γ.support.erase i).erase j, A i r * (γ r : ℤ)

private theorem rankTwoConst_nonneg [DecidableEq B] {i j : B} (γ : B →₀ ℕ)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) :
    1 ≤ rankTwoConst A i j γ := by
  rw [rankTwoConst]
  have hsum : ∑ r ∈ (γ.support.erase i).erase j, A i r * (γ r : ℤ) ≤ 0 := by
    refine Finset.sum_nonpos fun r hr ↦ ?_
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    exact mul_nonpos_of_nonpos_of_nonneg (hoff i r hri.symm) (Int.natCast_nonneg _)
  omega

include hdiag hoff hsymm in
private theorem cartanAffineStep_rankTwo_coords [DecidableEq B] {i j : B} (hij : i ≠ j)
    {γ : B →₀ ℕ} (hγ : hwtDeg A (fun _ ↦ 1) γ ≠ ⊥) :
    ∃ γ' : B →₀ ℕ,
      hwtDeg A (fun _ ↦ 1) γ' ≠ ⊥ ∧
      (γ' i : ℤ) = rankTwoConst A i j γ - (γ i : ℤ) - A i j * (γ j : ℤ) ∧
      (γ' j : ℤ) = (γ j : ℤ) ∧
      rankTwoConst A i j γ' = rankTwoConst A i j γ ∧
      rankTwoConst A j i γ' = rankTwoConst A j i γ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hγ
  obtain ⟨hw0, _, γ', hγ', hwmem⟩ :=
    hwtWeylOp_apply_mem_hwtDeg_of_ne_zero A hdiag hoff hsymm i hv hv0
  have hγ'ne : hwtDeg A (fun _ ↦ 1) γ' ≠ ⊥ := fun hbot ↦ hw0 (by rwa [hbot] at hwmem)
  have hcoord : ∀ r : B, r ≠ i → γ' r = γ r := by
    intro r hri
    have hr := DFunLike.congr_fun hγ' r
    rw [natToIntRootDeg_apply, cartanAffineStep_def, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne hri, smul_eq_mul, mul_zero, add_zero,
      natToIntRootDeg_apply] at hr
    exact Int.ofNat.inj hr
  have hsum_split : ∑ r ∈ γ.support, A i r * (γ r : ℤ) =
      2 * (γ i : ℤ) + A i j * (γ j : ℤ) +
        ∑ r ∈ (γ.support.erase i).erase j, A i r * (γ r : ℤ) := by
    have h1 : ∑ r ∈ γ.support, A i r * (γ r : ℤ) =
        2 * (γ i : ℤ) + ∑ r ∈ γ.support.erase i, A i r * (γ r : ℤ) := by
      by_cases hi : i ∈ γ.support
      · rw [← Finset.add_sum_erase _ _ hi, hdiag i]
      · rw [Finset.erase_eq_of_notMem hi, Finsupp.notMem_support_iff.mp hi]; simp
    have h2 : ∑ r ∈ γ.support.erase i, A i r * (γ r : ℤ) =
        A i j * (γ j : ℤ) + ∑ r ∈ (γ.support.erase i).erase j, A i r * (γ r : ℤ) := by
      by_cases hj : j ∈ γ.support.erase i
      · rw [← Finset.add_sum_erase _ _ hj]
      · rw [Finset.erase_eq_of_notMem hj]
        have hj0 : γ j = 0 := by
          rw [Finset.mem_erase, not_and_or] at hj
          exact Finsupp.notMem_support_iff.mp (hj.resolve_left (not_not.mpr hij.symm))
        simp [hj0]
    omega
  have hi_eq : (γ' i : ℤ) = rankTwoConst A i j γ - (γ i : ℤ) - A i j * (γ j : ℤ) := by
    have hi := DFunLike.congr_fun hγ' i
    rw [natToIntRootDeg_apply, cartanAffineStep_def, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, natToIntRootDeg_apply,
      ← hwtWeight_eq_natToIntRootDeg, hwtWeight_def, hsum_split] at hi
    rw [rankTwoConst]
    omega
  have hconst_eq : ∀ a b : B, (a = i ∧ b = j) ∨ (a = j ∧ b = i) →
      rankTwoConst A a b γ' = rankTwoConst A a b γ := by
    intro a b hab
    simp only [rankTwoConst]
    congr 1
    have hsupp : (γ'.support.erase a).erase b = (γ.support.erase a).erase b := by
      ext r
      simp only [Finset.mem_erase, Finsupp.mem_support_iff]
      have hri : r ≠ b → r ≠ a → r ≠ i := fun hrb hra ↦ by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      constructor
      · rintro ⟨hrb, hra, hne⟩; exact ⟨hrb, hra, by rwa [← hcoord r (hri hrb hra)]⟩
      · rintro ⟨hrb, hra, hne⟩; exact ⟨hrb, hra, by rwa [hcoord r (hri hrb hra)]⟩
    rw [hsupp]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrb := (Finset.mem_erase.mp hr).1
    have hra := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hri : r ≠ i := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    rw [hcoord r hri]
  exact ⟨γ', hγ'ne, hi_eq, by rw [hcoord j hij.symm],
    hconst_eq i j (Or.inl ⟨rfl, rfl⟩), hconst_eq j i (Or.inr ⟨rfl, rfl⟩)⟩

include hdiag hoff hsymm in
private theorem rankTwo_bound_zero [DecidableEq B] {i j : B} (hij : i ≠ j) (h0 : A i j = 0)
    {γ : B →₀ ℕ} (hγ : hwtDeg A (fun _ ↦ 1) γ ≠ ⊥) :
    (γ i : ℤ) ≤ rankTwoConst A i j γ ∧ (γ j : ℤ) ≤ rankTwoConst A j i γ := by
  have h0' : A j i = 0 := (hsymm i j).mp h0
  obtain ⟨γ₁, _, h1i, -, -, -⟩ := cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij hγ
  obtain ⟨γ₂, _, h2j, -, -, -⟩ := cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij.symm hγ
  rw [h0] at h1i; rw [h0'] at h2j; omega

include hdiag hoff hsymm in
private theorem rankTwo_bound_one [DecidableEq B] {i j : B} (hij : i ≠ j)
    (h1 : A i j = -1) (h2 : A j i = -1) {γ : B →₀ ℕ} (hγ : hwtDeg A (fun _ ↦ 1) γ ≠ ⊥) :
    (γ i : ℤ) ≤ rankTwoConst A i j γ + rankTwoConst A j i γ ∧
      (γ j : ℤ) ≤ rankTwoConst A i j γ + rankTwoConst A j i γ := by
  obtain ⟨γ₁, hγ₁, h1i, h1j, hc1i, hc1j⟩ :=
    cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij hγ
  obtain ⟨γ₂, _, h2j, -, -, -⟩ := cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij.symm hγ₁
  obtain ⟨δ₁, hδ₁, hd1j, hd1i, hdc1j, hdc1i⟩ :=
    cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij.symm hγ
  obtain ⟨δ₂, _, hd2i, -, -, -⟩ := cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij hδ₁
  rw [h1] at h1i hd2i; rw [h2] at h2j hd1j
  rw [hc1j, h1i, h1j] at h2j; rw [hdc1i, hd1j, hd1i] at hd2i
  omega

include hdiag hoff hsymm in
private theorem rankTwo_bound_two [DecidableEq B] {i j : B} (hij : i ≠ j)
    (h1 : A i j = -1) (h2 : A j i = -2) {γ : B →₀ ℕ} (hγ : hwtDeg A (fun _ ↦ 1) γ ≠ ⊥) :
    (γ i : ℤ) ≤ 2 * rankTwoConst A i j γ + rankTwoConst A j i γ ∧
      (γ j : ℤ) ≤ 2 * rankTwoConst A i j γ + 2 * rankTwoConst A j i γ := by
  obtain ⟨γ₁, hγ₁, h1i, h1j, hc1i, hc1j⟩ :=
    cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij hγ
  obtain ⟨γ₂, hγ₂, h2j, h2i, hc2j, hc2i⟩ :=
    cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij.symm hγ₁
  obtain ⟨γ₃, _, h3i, -, -, -⟩ := cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij hγ₂
  obtain ⟨δ₁, hδ₁, hd1j, hd1i, hdc1j, hdc1i⟩ :=
    cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij.symm hγ
  obtain ⟨δ₂, hδ₂, hd2i, hd2j, hdc2i, hdc2j⟩ :=
    cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij hδ₁
  obtain ⟨δ₃, _, hd3j, -, -, -⟩ := cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij.symm hδ₂
  rw [h1] at h1i h3i hd2i; rw [h2] at h2j hd1j hd3j
  omega

include hdiag hoff hsymm in
private theorem rankTwo_bound_three [DecidableEq B] {i j : B} (hij : i ≠ j)
    (h1 : A i j = -1) (h2 : A j i = -3) {γ : B →₀ ℕ} (hγ : hwtDeg A (fun _ ↦ 1) γ ≠ ⊥) :
    (γ i : ℤ) ≤ 4 * rankTwoConst A i j γ + 2 * rankTwoConst A j i γ ∧
      (γ j : ℤ) ≤ 6 * rankTwoConst A i j γ + 4 * rankTwoConst A j i γ := by
  obtain ⟨γ₁, hγ₁, h1i, h1j, hc1i, hc1j⟩ :=
    cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij hγ
  obtain ⟨γ₂, hγ₂, h2j, h2i, hc2j, hc2i⟩ :=
    cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij.symm hγ₁
  obtain ⟨γ₃, hγ₃, h3i, h3j, hc3i, hc3j⟩ :=
    cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij hγ₂
  obtain ⟨γ₄, hγ₄, h4j, h4i, hc4j, hc4i⟩ :=
    cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij.symm hγ₃
  obtain ⟨γ₅, hγ₅, h5i, h5j, hc5i, hc5j⟩ :=
    cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij hγ₄
  obtain ⟨γ₆, _, h6j, -, -, -⟩ := cartanAffineStep_rankTwo_coords A hdiag hoff hsymm hij.symm hγ₅
  rw [h1] at h1i h3i h5i; rw [h2] at h2j h4j h6j
  omega

include hdiag hoff hsymm in
/-- Unified rank-two weight bound for any finite Cartan bond `A i j * A j i ≤ 3`. -/
theorem exists_rankTwo_weight_bound {i j : B} (hij : i ≠ j) (hfin : A i j * A j i ≤ 3)
    (μ₀ : B →₀ ℕ) (hμi : μ₀ i = 0) (hμj : μ₀ j = 0) :
    ∃ N : ℕ, ∀ m n : ℕ,
      hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i m + Finsupp.single j n) ≠ ⊥ →
      m ≤ N ∧ n ≤ N := by
  classical
  let ci : ℤ := rankTwoConst A i j μ₀
  let cj : ℤ := rankTwoConst A j i μ₀
  have hci : 1 ≤ ci := rankTwoConst_nonneg A μ₀ hoff
  have hcj : 1 ≤ cj := rankTwoConst_nonneg A μ₀ hoff
  refine ⟨(6 * (ci + cj)).toNat, fun m n hne ↦ ?_⟩
  set γ := μ₀ + Finsupp.single i m + Finsupp.single j n
  have hγi : γ i = m := by simp [γ, hμi, hij]
  have hγj : γ j = n := by simp [γ, hμj, hij.symm]
  have hconst_i : rankTwoConst A i j γ = ci := by
    simp only [ci, rankTwoConst]
    congr 1
    have hsupp : (γ.support.erase i).erase j = (μ₀.support.erase i).erase j := by
      ext r
      simp only [Finset.mem_erase, Finsupp.mem_support_iff, γ, Finsupp.add_apply]
      constructor
      · rintro ⟨hrj, hri, hne'⟩
        exact ⟨hrj, hri, by simpa [Finsupp.single_eq_of_ne hri,
          Finsupp.single_eq_of_ne hrj] using hne'⟩
      · rintro ⟨hrj, hri, hne'⟩
        exact ⟨hrj, hri, by simpa [Finsupp.single_eq_of_ne hri,
          Finsupp.single_eq_of_ne hrj] using hne'⟩
    rw [hsupp]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrj := (Finset.mem_erase.mp hr).1
    have hri := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    rw [show γ r = μ₀ r by simp [γ, Finsupp.single_eq_of_ne hri, Finsupp.single_eq_of_ne hrj]]
  have hconst_j : rankTwoConst A j i γ = cj := by
    simp only [cj, rankTwoConst]
    congr 1
    have hsupp : (γ.support.erase j).erase i = (μ₀.support.erase j).erase i := by
      ext r
      simp only [Finset.mem_erase, Finsupp.mem_support_iff, γ, Finsupp.add_apply]
      constructor
      · rintro ⟨hri, hrj, hne'⟩
        exact ⟨hri, hrj, by simpa [Finsupp.single_eq_of_ne hri,
          Finsupp.single_eq_of_ne hrj] using hne'⟩
      · rintro ⟨hri, hrj, hne'⟩
        exact ⟨hri, hrj, by simpa [Finsupp.single_eq_of_ne hri,
          Finsupp.single_eq_of_ne hrj] using hne'⟩
    rw [hsupp]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hri := (Finset.mem_erase.mp hr).1
    have hrj := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    rw [show γ r = μ₀ r by simp [γ, Finsupp.single_eq_of_ne hri, Finsupp.single_eq_of_ne hrj]]
  have hAij : A i j ≤ 0 := hoff i j hij
  have hAji : A j i ≤ 0 := hoff j i hij.symm
  have hcases : (A i j = 0) ∨ (A i j = -1 ∧ A j i = -1) ∨
      (A i j = -1 ∧ A j i = -2) ∨ (A i j = -2 ∧ A j i = -1) ∨
      (A i j = -1 ∧ A j i = -3) ∨ (A i j = -3 ∧ A j i = -1) := by
    by_cases hz : A i j = 0
    · exact Or.inl hz
    · have hz' : A j i ≠ 0 := fun h ↦ hz ((hsymm i j).mpr h)
      have ha : 1 ≤ -A i j := by omega
      have hb : 1 ≤ -A j i := by omega
      have hp : (-A i j) * (-A j i) ≤ 3 := by nlinarith
      have ha3 : -A i j ≤ 3 := by nlinarith
      have hb3 : -A j i ≤ 3 := by nlinarith
      have ha_cases : -A i j = 1 ∨ -A i j = 2 ∨ -A i j = 3 := by omega
      have hb_cases : -A j i = 1 ∨ -A j i = 2 ∨ -A j i = 3 := by omega
      rcases ha_cases with h | h | h <;> rcases hb_cases with h' | h' | h' <;>
        (try omega) <;> nlinarith
  rcases hcases with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ⟨hm, hn⟩ := rankTwo_bound_zero A hdiag hoff hsymm hij h0 hne
    simp only [hγi, hγj, hconst_i, hconst_j] at hm hn; omega
  · have ⟨hm, hn⟩ := rankTwo_bound_one A hdiag hoff hsymm hij h1 h2 hne
    simp only [hγi, hγj, hconst_i, hconst_j] at hm hn; omega
  · have ⟨hm, hn⟩ := rankTwo_bound_two A hdiag hoff hsymm hij h1 h2 hne
    simp only [hγi, hγj, hconst_i, hconst_j] at hm hn; omega
  · have ⟨hn, hm⟩ := rankTwo_bound_two A hdiag hoff hsymm hij.symm h2 h1 hne
    simp only [hγi, hγj, hconst_i, hconst_j] at hm hn; omega
  · have ⟨hm, hn⟩ := rankTwo_bound_three A hdiag hoff hsymm hij h1 h2 hne
    simp only [hγi, hγj, hconst_i, hconst_j] at hm hn; omega
  · have ⟨hn, hm⟩ := rankTwo_bound_three A hdiag hoff hsymm hij.symm h2 h1 hne
    simp only [hγi, hγj, hconst_i, hconst_j] at hm hn; omega

/-- The rank-two fiber `⨆ m n : ℕ, hwtDeg A (μ₀ + Finsupp.single i m + Finsupp.single j n)` over
an off-`{i, j}` multidegree `μ₀`. -/
noncomputable def hwtRankTwoFiber (i j : B) (μ₀ : B →₀ ℕ) :
    Submodule ℚ (hwtSpace A (fun _ ↦ 1)) :=
  ⨆ m : ℕ, ⨆ n : ℕ, hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i m + Finsupp.single j n)

/-- Definitional unfolding of `hwtRankTwoFiber`. -/
theorem hwtRankTwoFiber_def (i j : B) (μ₀ : B →₀ ℕ) :
    hwtRankTwoFiber A i j μ₀ =
      ⨆ m : ℕ, ⨆ n : ℕ,
        hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i m + Finsupp.single j n) := by
  rw [hwtRankTwoFiber]

/-- Every `hwtDeg A β` lies inside `hwtRankTwoFiber A i j ((β.erase i).erase j)`. -/
theorem hwtDeg_le_hwtRankTwoFiber {i j : B} (hij : i ≠ j) (β : B →₀ ℕ) :
    hwtDeg A (fun _ ↦ 1) β ≤ hwtRankTwoFiber A i j ((β.erase i).erase j) := by
  classical
  rw [hwtRankTwoFiber_def]
  have hβ : (β.erase i).erase j + Finsupp.single i (β i) + Finsupp.single j (β j) = β := by
    ext r
    by_cases hri : r = i
    · subst hri; simp [hij]
    · by_cases hrj : r = j
      · subst hrj; simp [hij.symm]
      · simp [hri, hrj]
  have hle :
      hwtDeg A (fun _ ↦ 1)
        ((β.erase i).erase j + Finsupp.single i (β i) + Finsupp.single j (β j)) ≤
      ⨆ m : ℕ, ⨆ n : ℕ,
        hwtDeg A (fun _ ↦ 1) ((β.erase i).erase j + Finsupp.single i m + Finsupp.single j n) :=
    le_trans (le_iSup (fun n ↦ hwtDeg A (fun _ ↦ 1)
        ((β.erase i).erase j + Finsupp.single i (β i) + Finsupp.single j n)) (β j))
      (le_iSup (fun m ↦ ⨆ n : ℕ, hwtDeg A (fun _ ↦ 1)
        ((β.erase i).erase j + Finsupp.single i m + Finsupp.single j n)) (β i))
  simpa [hβ] using hle

include hdiag hoff hsymm in
/-- At any finite Cartan bond `A i j * A j i ≤ 3` (`i ≠ j`), the rank-two fiber
`hwtRankTwoFiber A i j μ₀` (with `μ₀ i = 0, μ₀ j = 0`) is finite-dimensional over `ℚ`. -/
theorem finite_hwtRankTwoFiber {i j : B} (hij : i ≠ j) (hfin : A i j * A j i ≤ 3)
    {μ₀ : B →₀ ℕ} (hμi : μ₀ i = 0) (hμj : μ₀ j = 0) :
    Module.Finite ℚ (hwtRankTwoFiber A i j μ₀) := by
  obtain ⟨N, hN⟩ := exists_rankTwo_weight_bound A hdiag hoff hsymm hij hfin μ₀ hμi hμj
  have hEq : hwtRankTwoFiber A i j μ₀ =
      ⨆ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i p.1 + Finsupp.single j p.2) := by
    rw [hwtRankTwoFiber_def]
    refine le_antisymm ?_ (iSup₂_le fun p _ ↦
      le_trans (le_iSup (fun n ↦
          hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i p.1 + Finsupp.single j n)) p.2)
        (le_iSup (fun m ↦ ⨆ n : ℕ,
          hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i m + Finsupp.single j n)) p.1))
    refine iSup_le fun m ↦ iSup_le fun n ↦ ?_
    by_cases hbot : hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i m + Finsupp.single j n) = ⊥
    · rw [hbot]; exact bot_le
    · obtain ⟨hm, hn⟩ := hN m n hbot
      exact le_iSup₂ (f := fun (p : ℕ × ℕ) _ ↦
          hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i p.1 + Finsupp.single j p.2))
        (m, n) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm),
          Finset.mem_range.mpr (Nat.lt_succ_of_le hn)⟩)
  rw [hEq]
  have : ∀ p : ℕ × ℕ, Module.Finite ℚ
      (hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i p.1 + Finsupp.single j p.2)) := fun p ↦
    finite_hwtDeg A hdiag hoff hsymm _
  exact finite_biSup_finset (Finset.range (N + 1) ×ˢ Finset.range (N + 1))
    (fun p ↦ hwtDeg A (fun _ ↦ 1) (μ₀ + Finsupp.single i p.1 + Finsupp.single j p.2))

private theorem hwtRankTwoFiber_stable_E_left {i j : B} (hij : i ≠ j) {μ₀ : B →₀ ℕ}
    (hμi : μ₀ i = 0) {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtRankTwoFiber A i j μ₀) :
    hwtE A (fun _ ↦ 1) hdiag hoff hsymm i v ∈ hwtRankTwoFiber A i j μ₀ := by
  classical
  have hle : hwtRankTwoFiber A i j μ₀ ≤ (hwtRankTwoFiber A i j μ₀).comap
      (hwtE A (fun _ ↦ 1) hdiag hoff hsymm i) := by
    rw [hwtRankTwoFiber_def]
    refine iSup_le fun m ↦ iSup_le fun n x hx ↦ ?_
    rw [Submodule.mem_comap]
    rcases m with _ | m
    · have h0 : (μ₀ + Finsupp.single i 0 + Finsupp.single j n : B →₀ ℕ) i = 0 := by
        simp [hμi, hij]
      rw [hwtE_apply_eq_zero_of_mem_hwtDeg A (fun _ ↦ 1) hdiag hoff hsymm i h0 hx]
      exact zero_mem _
    · have hsub : μ₀ + Finsupp.single i (m + 1) + Finsupp.single j n - Finsupp.single i 1 =
          μ₀ + Finsupp.single i m + Finsupp.single j n := by
        ext r; by_cases hri : r = i
        · subst hri; simp [hij]
        · simp [hri]
      exact Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem n
        (hsub ▸ hwtE_apply_mem_hwtDeg A (fun _ ↦ 1) hdiag hoff hsymm i hx))
  exact hle hv

private theorem hwtRankTwoFiber_stable_E_right {i j : B} (hij : i ≠ j) {μ₀ : B →₀ ℕ}
    (hμj : μ₀ j = 0) {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtRankTwoFiber A i j μ₀) :
    hwtE A (fun _ ↦ 1) hdiag hoff hsymm j v ∈ hwtRankTwoFiber A i j μ₀ := by
  classical
  have hle : hwtRankTwoFiber A i j μ₀ ≤ (hwtRankTwoFiber A i j μ₀).comap
      (hwtE A (fun _ ↦ 1) hdiag hoff hsymm j) := by
    rw [hwtRankTwoFiber_def]
    refine iSup_le fun m ↦ iSup_le fun n x hx ↦ ?_
    rw [Submodule.mem_comap]
    rcases n with _ | n
    · have h0 : (μ₀ + Finsupp.single i m + Finsupp.single j 0 : B →₀ ℕ) j = 0 := by
        simp [hμj, hij.symm]
      rw [hwtE_apply_eq_zero_of_mem_hwtDeg A (fun _ ↦ 1) hdiag hoff hsymm j h0 hx]
      exact zero_mem _
    · have hsub : μ₀ + Finsupp.single i m + Finsupp.single j (n + 1) - Finsupp.single j 1 =
          μ₀ + Finsupp.single i m + Finsupp.single j n := by
        ext r; by_cases hrj : r = j
        · subst hrj; simp [hij.symm]
        · simp [hrj]
      exact Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem n
        (hsub ▸ hwtE_apply_mem_hwtDeg A (fun _ ↦ 1) hdiag hoff hsymm j hx))
  exact hle hv

private theorem hwtRankTwoFiber_stable_F_left (i j : B) (μ₀ : B →₀ ℕ)
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtRankTwoFiber A i j μ₀) :
    hwtF A (fun _ ↦ 1) i v ∈ hwtRankTwoFiber A i j μ₀ := by
  have hle :
      hwtRankTwoFiber A i j μ₀ ≤ (hwtRankTwoFiber A i j μ₀).comap (hwtF A (fun _ ↦ 1) i) := by
    rw [hwtRankTwoFiber_def]
    refine iSup_le fun m ↦ iSup_le fun n x hx ↦ ?_
    rw [Submodule.mem_comap]
    have hadd : μ₀ + Finsupp.single i m + Finsupp.single j n + Finsupp.single i 1 =
        μ₀ + Finsupp.single i (m + 1) + Finsupp.single j n := by
      rw [add_right_comm, add_assoc μ₀, ← Finsupp.single_add]
    exact Submodule.mem_iSup_of_mem (m + 1) (Submodule.mem_iSup_of_mem n
      (hadd ▸ hwtF_apply_mem_hwtDeg A (fun _ ↦ 1) i hx))
  exact hle hv

private theorem hwtRankTwoFiber_stable_F_right (i j : B) (μ₀ : B →₀ ℕ)
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtRankTwoFiber A i j μ₀) :
    hwtF A (fun _ ↦ 1) j v ∈ hwtRankTwoFiber A i j μ₀ := by
  have hle :
      hwtRankTwoFiber A i j μ₀ ≤ (hwtRankTwoFiber A i j μ₀).comap (hwtF A (fun _ ↦ 1) j) := by
    rw [hwtRankTwoFiber_def]
    refine iSup_le fun m ↦ iSup_le fun n x hx ↦ ?_
    rw [Submodule.mem_comap]
    have hadd : μ₀ + Finsupp.single i m + Finsupp.single j n + Finsupp.single j 1 =
        μ₀ + Finsupp.single i m + Finsupp.single j (n + 1) := by
      rw [add_assoc, ← Finsupp.single_add]
    exact Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem (n + 1)
      (hadd ▸ hwtF_apply_mem_hwtDeg A (fun _ ↦ 1) j hx))
  exact hle hv

private theorem hwtRankTwoFiber_stable_H (i j k : B) (μ₀ : B →₀ ℕ)
    {v : hwtSpace A (fun _ ↦ 1)} (hv : v ∈ hwtRankTwoFiber A i j μ₀) :
    hwtH A (fun _ ↦ 1) k v ∈ hwtRankTwoFiber A i j μ₀ := by
  have hle :
      hwtRankTwoFiber A i j μ₀ ≤ (hwtRankTwoFiber A i j μ₀).comap (hwtH A (fun _ ↦ 1) k) := by
    rw [hwtRankTwoFiber_def]
    refine iSup_le fun m ↦ iSup_le fun n x hx ↦ ?_
    rw [Submodule.mem_comap, hwtH_apply_of_mem_hwtDeg_weight A k hx]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem n hx))
  exact hle hv

private theorem isSerreSystem_restrict_pair {i j : B} (hij : i ≠ j)
    {W : Submodule ℚ (hwtSpace A (fun _ ↦ 1))}
    (hWH : ∀ a : Fin 2, ∀ x ∈ W, hwtH A (fun _ ↦ 1) (![i, j] a) x ∈ W)
    (hWE : ∀ a : Fin 2, ∀ x ∈ W, hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] a) x ∈ W)
    (hWF : ∀ a : Fin 2, ∀ x ∈ W, hwtF A (fun _ ↦ 1) (![i, j] a) x ∈ W) :
    TauCeti.IsSerreSystem ℚ (A.submatrix ![i, j] ![i, j])
      (fun a ↦ (hwtH A (fun _ ↦ 1) (![i, j] a)).restrict (hWH a))
      (fun a ↦ (hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] a)).restrict (hWE a))
      (fun a ↦ (hwtF A (fun _ ↦ 1) (![i, j] a)).restrict (hWF a)) := by
  have hs := isSerreSystem_hwt A (fun _ ↦ 1) hdiag hoff hsymm
  have hinj : Function.Injective (![i, j] : Fin 2 → B) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hrestrict_ad : ∀ (f g : Module.End ℚ (hwtSpace A (fun _ ↦ 1)))
      (hf : ∀ x ∈ W, f x ∈ W) (hg : ∀ x ∈ W, g x ∈ W) (n : ℕ) (x : W),
      (((LieAlgebra.ad ℚ (Module.End ℚ W) (f.restrict hf) ^ n) (g.restrict hg)) x :
          hwtSpace A (fun _ ↦ 1)) =
        ((LieAlgebra.ad ℚ (Module.End ℚ (hwtSpace A (fun _ ↦ 1))) f ^ n) g)
          (x : hwtSpace A (fun _ ↦ 1)) := by
    intro f g hf hg n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply,
        pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
      change f (((LieAlgebra.ad ℚ (Module.End ℚ W) (f.restrict hf) ^ n) (g.restrict hg)) x :
          hwtSpace A (fun _ ↦ 1)) -
        (((LieAlgebra.ad ℚ (Module.End ℚ W) (f.restrict hf) ^ n) (g.restrict hg))
          ⟨f x, hf x x.2⟩ : hwtSpace A (fun _ ↦ 1)) = _
      rw [ih x, ih ⟨f x, hf x x.2⟩]; rfl
  refine
    { lie_H_H := fun a b ↦ by
        ext x; exact LinearMap.congr_fun (hs.lie_H_H (![i, j] a) (![i, j] b)) x
      lie_E_F_self := fun a ↦ by
        ext x; exact LinearMap.congr_fun (hs.lie_E_F_self (![i, j] a)) x
      lie_E_F_of_ne := fun a b hab ↦ by
        ext x; exact LinearMap.congr_fun (hs.lie_E_F_of_ne _ _ (hinj.ne hab)) x
      lie_H_E := fun a b ↦ by
        ext x; exact LinearMap.congr_fun (hs.lie_H_E (![i, j] a) (![i, j] b)) x
      lie_H_F := fun a b ↦ by
        ext x; exact LinearMap.congr_fun (hs.lie_H_F (![i, j] a) (![i, j] b)) x
      ad_pow_lie_E_E := fun a b ↦ by
        ext x
        have h := LinearMap.congr_fun (hs.ad_pow_lie_E_E (![i, j] a) (![i, j] b)) x
        have h1 := hrestrict_ad (hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] a))
          ⁅hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] a),
            hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] b)⁆
          (hWE a) (fun y hy ↦ sub_mem (hWE a _ (hWE b y hy)) (hWE b _ (hWE a y hy)))
          (-A (![i, j] a) (![i, j] b)).toNat x
        have hbrEq :
            ⁅(hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] a)).restrict (hWE a),
              (hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] b)).restrict (hWE b)⁆ =
            ⁅hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] a),
              hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] b)⁆.restrict
              (fun y hy ↦ sub_mem (hWE a _ (hWE b y hy)) (hWE b _ (hWE a y hy))) := by
          ext y; rfl
        simpa [Matrix.submatrix_apply, hbrEq, h1] using h
      ad_pow_lie_F_F := fun a b ↦ by
        ext x
        have h := LinearMap.congr_fun (hs.ad_pow_lie_F_F (![i, j] a) (![i, j] b)) x
        have h1 := hrestrict_ad (hwtF A (fun _ ↦ 1) (![i, j] a))
          ⁅hwtF A (fun _ ↦ 1) (![i, j] a), hwtF A (fun _ ↦ 1) (![i, j] b)⁆
          (hWF a) (fun y hy ↦ sub_mem (hWF a _ (hWF b y hy)) (hWF b _ (hWF a y hy)))
          (-A (![i, j] a) (![i, j] b)).toNat x
        have hbrEq :
            ⁅(hwtF A (fun _ ↦ 1) (![i, j] a)).restrict (hWF a),
              (hwtF A (fun _ ↦ 1) (![i, j] b)).restrict (hWF b)⁆ =
            ⁅hwtF A (fun _ ↦ 1) (![i, j] a), hwtF A (fun _ ↦ 1) (![i, j] b)⁆.restrict
              (fun y hy ↦ sub_mem (hWF a _ (hWF b y hy)) (hWF b _ (hWF a y hy))) := by
          ext y; rfl
        simpa [Matrix.submatrix_apply, hbrEq, h1] using h }

private theorem hwtWeylOp_word_eq_of_rankTwoFiber {i j : B} (hij : i ≠ j)
    (hfin : A i j * A j i ≤ 3) (w₁ w₂ : List Bool)
    (hbraid : ∀ (W : Submodule ℚ (hwtSpace A (fun _ ↦ 1))),
      (∀ a : Fin 2, ∀ x ∈ W, hwtH A (fun _ ↦ 1) (![i, j] a) x ∈ W) →
      ∀ (hWE : ∀ a : Fin 2, ∀ x ∈ W, hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] a) x ∈ W)
      (hWF : ∀ a : Fin 2, ∀ x ∈ W, hwtF A (fun _ ↦ 1) (![i, j] a) x ∈ W)
      (hE0 : IsNilpotent ((hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] 0)).restrict (hWE 0)))
      (hF0 : IsNilpotent ((hwtF A (fun _ ↦ 1) (![i, j] 0)).restrict (hWF 0)))
      (hE1 : IsNilpotent ((hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] 1)).restrict (hWE 1)))
      (hF1 : IsNilpotent ((hwtF A (fun _ ↦ 1) (![i, j] 1)).restrict (hWF 1))),
      (w₁.map fun b ↦ if b then TauCeti.weylUnit hE0 hF0 else TauCeti.weylUnit hE1 hF1).prod =
        (w₂.map fun b ↦ if b then TauCeti.weylUnit hE0 hF0 else TauCeti.weylUnit hE1 hF1).prod) :
    (w₁.map fun b ↦ if b then hwtWeylOp A hdiag hoff hsymm i
        else hwtWeylOp A hdiag hoff hsymm j).prod =
      (w₂.map fun b ↦ if b then hwtWeylOp A hdiag hoff hsymm i
        else hwtWeylOp A hdiag hoff hsymm j).prod := by
  classical
  apply LinearEquiv.ext
  intro v
  have hvtop : v ∈ ⨆ β : B →₀ ℕ, hwtDeg A (fun _ ↦ 1) β := by
    rw [(DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      (isInternal_hwtDeg A (fun _ ↦ 1)) |>.2]
    trivial
  induction hvtop using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mem β x hx =>
    let μ₀ : B →₀ ℕ := (β.erase i).erase j
    have hμi : μ₀ i = 0 := by simp [μ₀, hij]
    have hμj : μ₀ j = 0 := by simp [μ₀]
    let W := hwtRankTwoFiber A i j μ₀
    have : Module.Finite ℚ W := finite_hwtRankTwoFiber A hdiag hoff hsymm hij hfin hμi hμj
    have hWH : ∀ a : Fin 2, ∀ y ∈ W, hwtH A (fun _ ↦ 1) (![i, j] a) y ∈ W := fun a y hy ↦
      hwtRankTwoFiber_stable_H A i j (![i, j] a) μ₀ hy
    have hWE : ∀ a : Fin 2, ∀ y ∈ W, hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] a) y ∈ W := by
      intro a y hy
      fin_cases a
      · exact hwtRankTwoFiber_stable_E_left A hdiag hoff hsymm hij hμi hy
      · exact hwtRankTwoFiber_stable_E_right A hdiag hoff hsymm hij hμj hy
    have hWF : ∀ a : Fin 2, ∀ y ∈ W, hwtF A (fun _ ↦ 1) (![i, j] a) y ∈ W := by
      intro a y hy
      fin_cases a
      · exact hwtRankTwoFiber_stable_F_left A i j μ₀ hy
      · exact hwtRankTwoFiber_stable_F_right A i j μ₀ hy
    have hE0 : IsNilpotent ((hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] 0)).restrict (hWE 0)) :=
      isNilpotent_restrict_of_finite _
        (exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm _) _
    have hF0 : IsNilpotent ((hwtF A (fun _ ↦ 1) (![i, j] 0)).restrict (hWF 0)) :=
      isNilpotent_restrict_of_finite _ (exists_hwtF_pow_apply_eq_zero A (fun _ ↦ 1) _) _
    have hE1 : IsNilpotent ((hwtE A (fun _ ↦ 1) hdiag hoff hsymm (![i, j] 1)).restrict (hWE 1)) :=
      isNilpotent_restrict_of_finite _
        (exists_hwtE_pow_apply_eq_zero A (fun _ ↦ 1) hdiag hoff hsymm _) _
    have hF1 : IsNilpotent ((hwtF A (fun _ ↦ 1) (![i, j] 1)).restrict (hWF 1)) :=
      isNilpotent_restrict_of_finite _ (exists_hwtF_pow_apply_eq_zero A (fun _ ↦ 1) _) _
    have hword_apply : ∀ (w : List Bool) (y : W),
        ((w.map fun b ↦ if b then hwtWeylOp A hdiag hoff hsymm i
            else hwtWeylOp A hdiag hoff hsymm j).prod (y : hwtSpace A (fun _ ↦ 1))) =
          (((w.map fun b ↦ if b then TauCeti.weylUnit hE0 hF0
            else TauCeti.weylUnit hE1 hF1).prod : (Module.End ℚ W)ˣ) : Module.End ℚ W) y := by
      intro w
      induction w with
      | nil => intro y; simp
      | cons b w ih =>
        intro y
        simp only [List.map_cons, List.prod_cons, Units.val_mul, mul_apply_eq_comp]
        rw [ih y]
        cases b
        · exact hwtWeylOp_apply_eq_weylUnit_restrict A hdiag hoff hsymm j
            (hWE 1) (hWF 1) hE1 hF1 _
        · exact hwtWeylOp_apply_eq_weylUnit_restrict A hdiag hoff hsymm i
            (hWE 0) (hWF 0) hE0 hF0 _
    have hxW : x ∈ W := hwtDeg_le_hwtRankTwoFiber A hij β hx
    rw [hword_apply w₁ ⟨x, hxW⟩, hword_apply w₂ ⟨x, hxW⟩,
      hbraid W hWH hWE hWF hE0 hF0 hE1 hF1]

/-- **Length-two Coxeter braid relation on `hwtSpace A`**: when `A i j = 0`, `hwtWeylOp i` and
`hwtWeylOp j` commute. -/
theorem hwtWeylOp_braid_two {i j : B} (h0 : A i j = 0) :
    hwtWeylOp A hdiag hoff hsymm i * hwtWeylOp A hdiag hoff hsymm j =
      hwtWeylOp A hdiag hoff hsymm j * hwtWeylOp A hdiag hoff hsymm i := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have h := hwtWeylOp_word_eq_of_rankTwoFiber A hdiag hoff hsymm hij
    (by rw [h0, zero_mul]; omega) [true, false] [false, true]
    (fun W hWH hWE hWF hE0 hF0 hE1 hF1 ↦ by
      have hs := isSerreSystem_restrict_pair A hdiag hoff hsymm hij hWH hWE hWF
      simpa using hs.weylUnit_braid_of_cartan_eq_zero (i := 0) (j := 1)
        (by simpa [Matrix.submatrix_apply] using h0) hE0 hF0 hE1 hF1)
  simpa using h

/-- **Length-three Coxeter braid relation on `hwtSpace A`**: when `A i j * A j i = 1`,
`s_i * s_j * s_i = s_j * s_i * s_j`. -/
theorem hwtWeylOp_braid_three {i j : B} (h1 : A i j * A j i = 1) :
    hwtWeylOp A hdiag hoff hsymm i * hwtWeylOp A hdiag hoff hsymm j *
        hwtWeylOp A hdiag hoff hsymm i =
      hwtWeylOp A hdiag hoff hsymm j * hwtWeylOp A hdiag hoff hsymm i *
        hwtWeylOp A hdiag hoff hsymm j := by
  have hij : i ≠ j := by rintro rfl; rw [hdiag i] at h1; omega
  have hle1 : A i j ≤ -1 := by
    have h0 : A i j ≠ 0 := by intro h; rw [h, zero_mul] at h1; omega
    have := hoff i j hij; omega
  have hle2 : A j i ≤ -1 := by
    have h0 : A j i ≠ 0 := by intro h; rw [h, mul_zero] at h1; omega
    have := hoff j i hij.symm; omega
  have hAij : A i j = -1 := by nlinarith
  have hAji : A j i = -1 := by nlinarith
  have h := hwtWeylOp_word_eq_of_rankTwoFiber A hdiag hoff hsymm hij (by omega)
    [true, false, true] [false, true, false]
    (fun W hWH hWE hWF hE0 hF0 hE1 hF1 ↦ by
      have hs := isSerreSystem_restrict_pair A hdiag hoff hsymm hij hWH hWE hWF
      simpa [mul_assoc] using hs.weylUnit_braid_of_cartan_eq_neg_one (i := 0) (j := 1)
        (by simpa [Matrix.submatrix_apply] using hdiag i)
        (by simpa [Matrix.submatrix_apply] using hdiag j)
        (by simpa [Matrix.submatrix_apply] using hAij)
        (by simpa [Matrix.submatrix_apply] using hAji) hE0 hF0 hE1 hF1)
  simpa [mul_assoc] using h

/-- **Length-four Coxeter braid relation on `hwtSpace A`**: when `A i j * A j i = 2`,
`s_i * s_j * s_i * s_j = s_j * s_i * s_j * s_i`. -/
theorem hwtWeylOp_braid_four {i j : B} (h2 : A i j * A j i = 2) :
    hwtWeylOp A hdiag hoff hsymm i * hwtWeylOp A hdiag hoff hsymm j *
        hwtWeylOp A hdiag hoff hsymm i * hwtWeylOp A hdiag hoff hsymm j =
      hwtWeylOp A hdiag hoff hsymm j * hwtWeylOp A hdiag hoff hsymm i *
        hwtWeylOp A hdiag hoff hsymm j * hwtWeylOp A hdiag hoff hsymm i := by
  have hij : i ≠ j := by rintro rfl; rw [hdiag i] at h2; omega
  have hcases : (A i j = -1 ∧ A j i = -2) ∨ (A i j = -2 ∧ A j i = -1) := by
    have hle1 : A i j ≤ -1 := by
      have h0 : A i j ≠ 0 := by intro h; rw [h, zero_mul] at h2; omega
      have := hoff i j hij; omega
    have hle2 : A j i ≤ -1 := by
      have h0 : A j i ≠ 0 := by intro h; rw [h, mul_zero] at h2; omega
      have := hoff j i hij.symm; omega
    have ha : -A i j ≤ 2 := by nlinarith
    have hb : -A j i ≤ 2 := by nlinarith
    have ha_c : A i j = -1 ∨ A i j = -2 := by omega
    rcases ha_c with h | h <;> [exact Or.inl ⟨h, by nlinarith⟩; exact Or.inr ⟨h, by nlinarith⟩]
  have h := hwtWeylOp_word_eq_of_rankTwoFiber A hdiag hoff hsymm hij (by omega)
    [true, false, true, false] [false, true, false, true]
    (fun W hWH hWE hWF hE0 hF0 hE1 hF1 ↦ by
      have hs := isSerreSystem_restrict_pair A hdiag hoff hsymm hij hWH hWE hWF
      rcases hcases with ⟨hAij, hAji⟩ | ⟨hAij, hAji⟩
      · simpa [mul_assoc] using hs.weylUnit_braid_of_cartan_eq_neg_two (i := 0) (j := 1)
          (by simpa [Matrix.submatrix_apply] using hdiag i)
          (by simpa [Matrix.submatrix_apply] using hdiag j)
          (by simpa [Matrix.submatrix_apply] using hAij)
          (by simpa [Matrix.submatrix_apply] using hAji) hE0 hF0 hE1 hF1
      · simpa [mul_assoc] using (hs.weylUnit_braid_of_cartan_eq_neg_two (i := 1) (j := 0)
          (by simpa [Matrix.submatrix_apply] using hdiag j)
          (by simpa [Matrix.submatrix_apply] using hdiag i)
          (by simpa [Matrix.submatrix_apply] using hAji)
          (by simpa [Matrix.submatrix_apply] using hAij) hE1 hF1 hE0 hF0).symm)
  simpa [mul_assoc] using h

/-- **Length-six Coxeter braid relation on `hwtSpace A`**: when `A i j * A j i = 3`,
`s_i * s_j * s_i * s_j * s_i * s_j = s_j * s_i * s_j * s_i * s_j * s_i`. -/
theorem hwtWeylOp_braid_six {i j : B} (h3 : A i j * A j i = 3) :
    hwtWeylOp A hdiag hoff hsymm i * hwtWeylOp A hdiag hoff hsymm j *
        hwtWeylOp A hdiag hoff hsymm i * hwtWeylOp A hdiag hoff hsymm j *
        hwtWeylOp A hdiag hoff hsymm i * hwtWeylOp A hdiag hoff hsymm j =
      hwtWeylOp A hdiag hoff hsymm j * hwtWeylOp A hdiag hoff hsymm i *
        hwtWeylOp A hdiag hoff hsymm j * hwtWeylOp A hdiag hoff hsymm i *
        hwtWeylOp A hdiag hoff hsymm j * hwtWeylOp A hdiag hoff hsymm i := by
  have hij : i ≠ j := by rintro rfl; rw [hdiag i] at h3; omega
  have hcases : (A i j = -1 ∧ A j i = -3) ∨ (A i j = -3 ∧ A j i = -1) := by
    have hle1 : A i j ≤ -1 := by
      have h0 : A i j ≠ 0 := by intro h; rw [h, zero_mul] at h3; omega
      have := hoff i j hij; omega
    have hle2 : A j i ≤ -1 := by
      have h0 : A j i ≠ 0 := by intro h; rw [h, mul_zero] at h3; omega
      have := hoff j i hij.symm; omega
    have ha : -A i j ≤ 3 := by nlinarith
    have hb : -A j i ≤ 3 := by nlinarith
    have ha_c : A i j = -1 ∨ A i j = -2 ∨ A i j = -3 := by omega
    rcases ha_c with h | h | h
    · exact Or.inl ⟨h, by nlinarith⟩
    · exfalso; rw [h] at h3; omega
    · exact Or.inr ⟨h, by nlinarith⟩
  have h := hwtWeylOp_word_eq_of_rankTwoFiber A hdiag hoff hsymm hij (by omega)
    [true, false, true, false, true, false] [false, true, false, true, false, true]
    (fun W hWH hWE hWF hE0 hF0 hE1 hF1 ↦ by
      have hs := isSerreSystem_restrict_pair A hdiag hoff hsymm hij hWH hWE hWF
      rcases hcases with ⟨hAij, hAji⟩ | ⟨hAij, hAji⟩
      · simpa [mul_assoc] using
          hs.weylUnit_braid_of_cartan_eq_neg_three_triple_bond_braid (i := 0) (j := 1)
          (by simpa [Matrix.submatrix_apply] using hdiag i)
          (by simpa [Matrix.submatrix_apply] using hdiag j)
          (by simpa [Matrix.submatrix_apply] using hAij)
          (by simpa [Matrix.submatrix_apply] using hAji) hE0 hF0 hE1 hF1
      · simpa [mul_assoc] using hs.weylUnit_braid_of_cartan_eq_neg_three_symm (i := 0) (j := 1)
          (by simpa [Matrix.submatrix_apply] using hdiag i)
          (by simpa [Matrix.submatrix_apply] using hdiag j)
          (by simpa [Matrix.submatrix_apply] using hAij)
          (by simpa [Matrix.submatrix_apply] using hAji) hE0 hF0 hE1 hF1)
  simpa [mul_assoc] using h

end RankTwoBraid

end AlgebraicGeometry.Parahoric
