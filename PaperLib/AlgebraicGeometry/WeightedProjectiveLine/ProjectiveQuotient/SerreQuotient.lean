module

public import PaperLib.AlgebraicGeometry.Noncommutative.SerreQuotient
public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.ProjectiveQuotient.GradedMod

import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.CoordinateAlgebra.Basis

/-!
# Artin–Zhang Serre Quotient Category and Torsion–Regular Separation

Given a Geigle–Lenzing homogeneous coordinate algebra `WeightedCoordAlg p lam`
($S(\mathbf{p}, \boldsymbol{\lambda})$) with coarsened $\mathbb{Z}$-grading `intPiece p lam`,
this module constructs the coarsened line bundles, twisting autoequivalences on the Artin–Zhang
Serre quotient category `Tail (intPiece p lam)`, the augmentation module $k_0$, and torsion vs
regular separation results:

1. **Coarsened shifted line bundles and Serre quotient shifts**: `coarsenedLineObj` in
   `TauCeti.GradedModuleCat (intPiece p lam)` with `coarsenedLineObjZeroIso` identifying the
   degree-zero bundle with `regular`, and descended twisting autoequivalences `coarsenedTailShift`
   with shift-commutation isomorphism `coarsenedTailShiftCommIso`.
2. **Augmentation module and torsion–regular separation**: the homogeneous augmentation ideal
   `augIdeal`, induced grading `augGrading`, and augmentation module `augModule`
   ($k_0 = S_{\mathbb{Z}}(\mathbf{p}, \boldsymbol{\lambda}) /
   S_{\mathbb{Z}}(\mathbf{p}, \boldsymbol{\lambda})_{\ge 1}$), together with separation of
   `augModule` (nonzero, right-bounded, zero in `Tail`) from `coarsenedLineObj` and `regular`
   (non-right-bounded, nonzero in `Tail`), packaged in the general separation theorem
   `serre_quotient_separation`.

## Main declarations

* `AlgebraicGeometry.WeightedCoordAlg.coarsenedLineObj`,
  `AlgebraicGeometry.WeightedCoordAlg.coarsenedLineObjZeroIso`,
  `AlgebraicGeometry.WeightedCoordAlg.coarsenedTailShift`,
  `AlgebraicGeometry.WeightedCoordAlg.coarsenedTailShiftCommIso`
* `AlgebraicGeometry.WeightedCoordAlg.augIdeal`,
  `AlgebraicGeometry.WeightedCoordAlg.augGrading`,
  `AlgebraicGeometry.WeightedCoordAlg.augModule`,
  `AlgebraicGeometry.WeightedCoordAlg.isRightBounded_augModule`,
  `AlgebraicGeometry.WeightedCoordAlg.isTailTorsion_augModule`,
  `AlgebraicGeometry.WeightedCoordAlg.isZero_tailQ_augModule`,
  `AlgebraicGeometry.WeightedCoordAlg.nontrivial_augModule`,
  `AlgebraicGeometry.WeightedCoordAlg.not_isZero_augModule`
* `AlgebraicGeometry.WeightedCoordAlg.not_isRightBounded_coarsenedLineObj`,
  `AlgebraicGeometry.WeightedCoordAlg.not_isZero_tailQ_coarsenedLineObj`,
  `AlgebraicGeometry.WeightedCoordAlg.not_isRightBounded_regular`,
  `AlgebraicGeometry.WeightedCoordAlg.not_isTailTorsion_regular`,
  `AlgebraicGeometry.WeightedCoordAlg.not_isZero_tailQ_regular`,
  `AlgebraicGeometry.WeightedCoordAlg.serre_quotient_separation`,
  `AlgebraicGeometry.WeightedCoordAlg.serre_quotient_separation_two_two_three_rat`
-/

public section

namespace AlgebraicGeometry

namespace WeightedCoordAlg

universe u

noncomputable section ArtinZhangSerreQuotient

open CategoryTheory Limits

variable {k : Type u} [CommRing k] {n : ℕ}

/-- Coarsened $\mathbb{Z}$-graded module $S(\mathbf{p}, \boldsymbol{\lambda})(\vec{y})_{\mathbb{Z}}$
in `TauCeti.GradedModuleCat (intPiece p lam)`. -/
abbrev coarsenedLineObj (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (y : StringGroup p) : TauCeti.GradedModuleCat.{u} (intPiece p lam) where
  carrier := WeightedCoordAlg p lam
  grading := (shiftedInternalGrading p lam y).coarsen (StringGroup.degree p)
  gradedSMul := ⟨fun {d₁ d₂} a m ha hm ↦ by
    rw [TauCeti.InternalGrading.coarsen_piece] at hm ⊢
    rw [intPiece_def] at ha
    refine TauCeti.coarsenGrading_induction
      (motive := fun a ↦ a • m ∈ TauCeti.coarsenGrading (shiftedInternalGrading p lam y).piece
        (StringGroup.degree p) (d₁ +ᵥ d₂)) ha
      (fun y₁ hy₁ a₁ ha₁ ↦ ?_) (by simp)
      (fun _ _ h₁ h₂ ↦ by rw [add_smul]; exact add_mem h₁ h₂)
    refine TauCeti.coarsenGrading_induction
      (motive := fun m ↦ a₁ • m ∈ TauCeti.coarsenGrading (shiftedInternalGrading p lam y).piece
        (StringGroup.degree p) (d₁ +ᵥ d₂)) hm
      (fun y₂ hy₂ m₂ hm₂ ↦ ?_) (by simp)
      (fun _ _ h₁ h₂ ↦ by rw [smul_add]; exact add_mem h₁ h₂)
    rw [vadd_eq_add, ← hy₁, ← hy₂, ← map_add]
    refine TauCeti.mem_coarsenGrading_of_mem (StringGroup.degree p) ?_
    rw [shiftedInternalGrading_piece] at hm₂ ⊢
    rw [show y + (y₁ + y₂) = y₁ + (y + y₂) by abel]
    exact mul_mem_piece p lam ha₁ hm₂⟩

/-- At `y = 0`, `coarsenedLineObj p lam 0` is canonically isomorphic in
`TauCeti.GradedModuleCat (intPiece p lam)` to `regular (𝒜 := intPiece p lam)`. -/
def coarsenedLineObjZeroIso (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    coarsenedLineObj p lam 0 ≅ TauCeti.GradedModuleCat.regular (𝒜 := intPiece p lam) := by
  have hpiece : ∀ d : ℤ,
      ((shiftedInternalGrading p lam 0).coarsen (StringGroup.degree p)).piece d =
        intPiece p lam d := fun d ↦ by
    rw [TauCeti.InternalGrading.coarsen_piece, intPiece_def]
    have hfun : (shiftedInternalGrading p lam 0).piece = piece p lam := by
      funext w; rw [shiftedInternalGrading_piece, zero_add]
    rw [hfun]
  refine TauCeti.GradedModuleCat.isoMk (LinearEquiv.refl (WeightedCoordAlg p lam) _) fun d x ↦ ?_
  change x ∈ ((shiftedInternalGrading p lam 0).coarsen (StringGroup.degree p)).piece d ↔ _
  rw [hpiece d, TauCeti.InternalGrading.ofDecomposition_piece]
  exact Iff.rfl

/-- Underlying forward linear map of `coarsenedLineObjZeroIso p lam` is the identity. -/
@[simp, grind =] theorem coarsenedLineObjZeroIso_hom_hom (p : Fin (n + 2) → ℕ)
    (lam : Fin n → k) :
    (coarsenedLineObjZeroIso p lam).hom.hom = LinearMap.id := by rfl

/-- Underlying inverse linear map of `coarsenedLineObjZeroIso p lam` is the identity. -/
@[simp, grind =] theorem coarsenedLineObjZeroIso_inv_hom (p : Fin (n + 2) → ℕ)
    (lam : Fin n → k) :
    (coarsenedLineObjZeroIso p lam).inv.hom = LinearMap.id := by rfl

/-- Underlying forward map of `coarsenedLineObjZeroIso p lam` is the identity on
`WeightedCoordAlg p lam`. -/
@[grind =] theorem coarsenedLineObjZeroIso_hom_apply (p : Fin (n + 2) → ℕ)
    (lam : Fin n → k) (x : WeightedCoordAlg p lam) :
    (coarsenedLineObjZeroIso p lam).hom.hom x = x := by rfl

/-- Underlying inverse map of `coarsenedLineObjZeroIso p lam` is the identity on
`WeightedCoordAlg p lam`. -/
@[grind =] theorem coarsenedLineObjZeroIso_inv_apply (p : Fin (n + 2) → ℕ)
    (lam : Fin n → k) (x : WeightedCoordAlg p lam) :
    (coarsenedLineObjZeroIso p lam).inv.hom x = x := by rfl

/-- Descended twisting autoequivalence $\mathcal{S}_s : \mathrm{Tail}(S_{\mathbb{Z}}) \simeq
\mathrm{Tail}(S_{\mathbb{Z}})$ (`s : ℤ`) on the Artin–Zhang Serre quotient category. -/
@[expose]
def coarsenedTailShift (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (s : ℤ) :
    TauCeti.GradedModuleCat.Tail.{u} (intPiece p lam) ≌
      TauCeti.GradedModuleCat.Tail.{u} (intPiece p lam) :=
  TauCeti.GradedModuleCat.tailShift.{u} (intPiece p lam) s

/-- Definitional unfolding of `coarsenedTailShift`. -/
theorem coarsenedTailShift_def (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (s : ℤ) :
    coarsenedTailShift p lam s = TauCeti.GradedModuleCat.tailShift (intPiece p lam) s := by rfl

/-- Natural isomorphism witnessing that `coarsenedTailShift p lam s` descends the grading shift
`M ↦ M{s}` along the exact localization functor `tailQ (intPiece p lam)`. -/
def coarsenedTailShiftCommIso (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (s : ℤ) :
    TauCeti.GradedModuleCat.tailQ.{u} (intPiece p lam) ⋙
        (coarsenedTailShift p lam s).functor ≅
      TauCeti.GradedModuleCat.shiftFunctor (𝒜 := intPiece p lam) s ⋙
        TauCeti.GradedModuleCat.tailQ.{u} (intPiece p lam) :=
  TauCeti.GradedModuleCat.tailShiftCommIso.{u} (intPiece p lam) s

/-- Positive-degree augmentation ideal
$S_{\mathbb{Z}}(\mathbf{p}, \boldsymbol{\lambda})_{\ge 1}$ generated by homogeneous elements of
coarsened `ℤ`-degree `≥ 1`. -/
def augIdeal (p : Fin (n + 2) → ℕ) (lam : Fin n → k) : Ideal (WeightedCoordAlg p lam) :=
  Ideal.span { s : WeightedCoordAlg p lam | ∃ d : ℤ, 1 ≤ d ∧ s ∈ intPiece p lam d }

/-- Definitional unfolding of `augIdeal`. -/
theorem augIdeal_def (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    augIdeal p lam =
      Ideal.span { s : WeightedCoordAlg p lam | ∃ d : ℤ, 1 ≤ d ∧ s ∈ intPiece p lam d } := by rfl

/-- `augIdeal p lam` is homogeneous for `intPiece p lam`. -/
@[simp] theorem isHomogeneous_augIdeal (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    (augIdeal p lam).IsHomogeneous (intPiece p lam) := by
  rw [augIdeal_def]
  refine Ideal.homogeneous_span (intPiece p lam) _ ?_
  rintro _ ⟨d, _, hs⟩; exact ⟨d, hs⟩

/-- For positive weights `0 < p i`, `augIdeal p lam` as a $k$-submodule equals
`⨆ d ≥ 1, intPiece p lam d`. -/
theorem augIdeal_restrictScalars_eq_iSup {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) :
    (augIdeal p lam).restrictScalars k = ⨆ (d : ℤ) (_ : 1 ≤ d), intPiece p lam d := by
  let Rreg := TauCeti.GradedModuleCat.regular (𝒜 := intPiece p lam)
  have hneg : ∀ d : ℤ, d < 0 → intPiece p lam d = ⊥ := fun d hd ↦ intPiece_eq_bot_of_neg hp lam hd
  have htail := Rreg.tailSubmodule_restrictScalars_eq_iSup hneg 1
  simp only [Rreg, TauCeti.InternalGrading.ofDecomposition_piece] at htail
  rw [← htail]
  refine le_antisymm ?_ fun x hx ↦ ?_
  · change augIdeal p lam ≤ Rreg.tailSubmodule hneg 1
    rw [augIdeal_def, Ideal.span_le]
    rintro s ⟨d, hd, hs⟩
    exact Rreg.mem_tailSubmodule_of_mem_piece hneg hd
      (by simpa [Rreg, TauCeti.InternalGrading.ofDecomposition_piece] using hs)
  · rw [htail] at hx
    refine Submodule.iSup_induction (motive := fun s ↦ s ∈ augIdeal p lam) _ hx
      (fun d s hs ↦ Submodule.iSup_induction (motive := fun s ↦ s ∈ augIdeal p lam) _ hs
        (fun hd z hz ↦ by rw [augIdeal_def]; exact Ideal.subset_span ⟨d, hd, hz⟩)
        (zero_mem _) (fun _ _ ↦ add_mem))
      (zero_mem _) (fun _ _ ↦ add_mem)

/-- `augIdeal p lam` is homogeneous with respect to `(ofDecomposition (intPiece p lam)).piece`. -/
theorem isHomogeneous_ofDecomposition_augIdeal (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    DirectSum.SetLike.IsHomogeneous
      (TauCeti.InternalGrading.ofDecomposition (intPiece p lam)).piece (augIdeal p lam) :=
  (TauCeti.InternalGrading.isHomogeneous_ofDecomposition_piece_iff (intPiece p lam)
    ((augIdeal p lam).restrictScalars k)).mpr (isHomogeneous_augIdeal p lam)

/-- Induced internal `ℤ`-grading on `WeightedCoordAlg p lam ⧸ augIdeal p lam`. -/
@[expose]
def augGrading (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    TauCeti.InternalGrading k (WeightedCoordAlg p lam ⧸ augIdeal p lam) ℤ :=
  (TauCeti.InternalGrading.ofDecomposition (intPiece p lam)).quotient
    (augIdeal p lam) (isHomogeneous_ofDecomposition_augIdeal p lam)

/-- Augmentation module $k_0 = S_{\mathbb{Z}}(\mathbf{p}, \boldsymbol{\lambda}) /
S_{\mathbb{Z}}(\mathbf{p}, \boldsymbol{\lambda})_{\ge 1}$ in
`TauCeti.GradedModuleCat (intPiece p lam)`. -/
abbrev augModule (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    TauCeti.GradedModuleCat.{u} (intPiece p lam) where
  carrier := WeightedCoordAlg p lam ⧸ augIdeal p lam
  grading := augGrading p lam
  gradedSMul := ⟨fun {_ _} a y ha hy ↦ by
    rw [augGrading, TauCeti.InternalGrading.mem_quotient_piece_iff,
      TauCeti.InternalGrading.ofDecomposition_piece] at hy ⊢
    obtain ⟨s, hs, rfl⟩ := hy
    exact ⟨a * s, SetLike.GradedMul.mul_mem ha hs, rfl⟩⟩

/-- Membership characterization for degree-`d` homogeneous elements of `augModule p lam`. -/
theorem mem_augModule_piece_iff (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (d : ℤ)
    (y : augModule p lam) :
    y ∈ (augModule p lam).grading.piece d ↔
      ∃ s ∈ intPiece p lam d, Submodule.Quotient.mk s = y := by
  change y ∈ ((TauCeti.InternalGrading.ofDecomposition (intPiece p lam)).quotient
    (augIdeal p lam) (isHomogeneous_ofDecomposition_augIdeal p lam)).piece d ↔ _
  rw [TauCeti.InternalGrading.mem_quotient_piece_iff,
    TauCeti.InternalGrading.ofDecomposition_piece]

/-- Every homogeneous piece of `augModule p lam` in degree `d ≥ 1` vanishes. -/
theorem augModule_piece_eq_bot_of_one_le (p : Fin (n + 2) → ℕ) (lam : Fin n → k) {d : ℤ}
    (hd : 1 ≤ d) : (augModule p lam).grading.piece d = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro y hy
  obtain ⟨s, hs, rfl⟩ := (mem_augModule_piece_iff p lam d y).mp hy
  rw [Submodule.Quotient.mk_eq_zero, augIdeal_def]
  exact Ideal.subset_span ⟨d, hd, hs⟩

/-- `augModule p lam` is right-bounded in `TauCeti.GradedModuleCat (intPiece p lam)`. -/
theorem isRightBounded_augModule (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    TauCeti.GradedModuleCat.isRightBounded (intPiece p lam) (augModule p lam) :=
  ⟨1, fun _ hd ↦ augModule_piece_eq_bot_of_one_le p lam hd⟩

/-- `augModule p lam` is tail-torsion in `TauCeti.GradedModuleCat (intPiece p lam)`. -/
theorem isTailTorsion_augModule (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    (augModule p lam).IsTailTorsion :=
  TauCeti.GradedModuleCat.isTailTorsion_of_isRightBounded (isRightBounded_augModule p lam)

/-- The image of `augModule p lam` in `Tail (intPiece p lam)` is a zero object. -/
theorem isZero_tailQ_augModule (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    IsZero ((TauCeti.GradedModuleCat.tailQ (intPiece p lam)).obj (augModule p lam)) :=
  (TauCeti.GradedModuleCat.isZero_tailQ_obj_iff (augModule p lam)).mpr
    (isRightBounded_augModule p lam)

/-- Over any nontrivial commutative ring `k` and positive weights `0 < p i`, `augModule p lam`
has a nontrivial underlying carrier (`1 ∉ augIdeal p lam`). -/
theorem nontrivial_augModule {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) : Nontrivial (augModule p lam) := by
  have _ := nontrivial_of_pos hp lam
  refine ⟨⟨Submodule.Quotient.mk (1 : WeightedCoordAlg p lam), 0, fun h ↦ ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero] at h
  have h' : (1 : WeightedCoordAlg p lam) ∈ (augIdeal p lam).restrictScalars k := h
  rw [augIdeal_restrictScalars_eq_iSup hp lam] at h'
  let Rreg := TauCeti.GradedModuleCat.regular (𝒜 := intPiece p lam)
  have hneg : ∀ d : ℤ, d < 0 → intPiece p lam d = ⊥ := fun d hd ↦ intPiece_eq_bot_of_neg hp lam hd
  have hmem : (1 : WeightedCoordAlg p lam) ∈ Rreg.tailSubmodule hneg 1 := by
    change (1 : WeightedCoordAlg p lam) ∈ (Rreg.tailSubmodule hneg 1).restrictScalars k
    rw [Rreg.tailSubmodule_restrictScalars_eq_iSup hneg 1]
    simpa only [Rreg, TauCeti.InternalGrading.ofDecomposition_piece] using h'
  have hdec0 := (Rreg.mem_tailSubmodule_iff hneg 1 1).mp hmem 0 (by omega)
  have h1_mem : (1 : WeightedCoordAlg p lam) ∈ Rreg.grading.piece 0 := by
    rw [TauCeti.InternalGrading.ofDecomposition_piece]; exact SetLike.GradedOne.one_mem
  have h1_eq : (DirectSum.decompose Rreg.grading.piece (1 : WeightedCoordAlg p lam) 0 :
      WeightedCoordAlg p lam) = 1 :=
    DirectSum.decompose_of_mem_same Rreg.grading.piece h1_mem
  exact one_ne_zero (h1_eq.symm.trans (congrArg Subtype.val hdec0))

/-- Over any nontrivial commutative ring `k` and positive weights `0 < p i`, `augModule p lam`
is not a zero object in `TauCeti.GradedModuleCat (intPiece p lam)`. -/
theorem not_isZero_augModule {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) : ¬ IsZero (augModule p lam) := by
  intro hZ
  have : Subsingleton (augModule p lam) :=
    ModuleCat.subsingleton_of_isZero (TauCeti.GradedModuleCat.toModuleCat.map_isZero hZ)
  have := nontrivial_augModule hp lam
  exact false_of_nontrivial_of_subsingleton (augModule p lam)

private lemma gen_zero_pow_mul_mem_piece_nsmul_canonical (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (m : ℕ) : gen p lam 0 ^ (m * p 0) ∈ piece p lam (m • StringGroup.canonical p) := by
  have hdeg : (m * p 0) • StringGroup.gen p 0 = m • StringGroup.canonical p := by
    rw [mul_comm m (p 0), mul_nsmul, StringGroup.nsmul_gen]
  exact hdeg ▸ gen_pow_mem_piece p lam 0 (m * p 0)

private lemma gen_zero_pow_mul_ne_zero {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) (m : ℕ) : gen p lam 0 ^ (m * p 0) ≠ 0 := by
  let idx : ReducedMonomialIdx p := (m * p 0, 0, fun j ↦ ⟨0, hp j.succ.succ⟩)
  have hne : reducedMonomialBasis hp lam idx ≠ 0 := (reducedMonomialBasis hp lam).ne_zero idx
  have hmon_eq : reducedMonomial p lam idx = gen p lam 0 ^ (m * p 0) := by
    simp [reducedMonomial_def, idx]
  rwa [reducedMonomialBasis_apply, hmon_eq] at hne

/-- Over any nontrivial commutative ring `k` and positive weights `0 < p i`, no coarsened shifted
line bundle `coarsenedLineObj p lam y` is right-bounded in `GradedModuleCat (intPiece p lam)`. -/
theorem not_isRightBounded_coarsenedLineObj {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    [Nontrivial k] (lam : Fin n → k) (y : StringGroup p) :
    ¬ TauCeti.GradedModuleCat.isRightBounded (intPiece p lam) (coarsenedLineObj p lam y) := by
  rw [TauCeti.GradedModuleCat.isRightBounded_iff]
  rintro ⟨N, hN⟩
  let m : ℕ := (max 0 (N + StringGroup.degree p y)).toNat
  have hm_ge : N + StringGroup.degree p y ≤ (m : ℤ) := by
    rw [show (m : ℤ) = max 0 (N + StringGroup.degree p y) from
      Int.toNat_of_nonneg (le_max_left _ _)]
    exact le_max_right _ _
  have hlcm_ge : (1 : ℤ) ≤ (lcmWeight p : ℤ) := by exact_mod_cast lcmWeight_pos hp
  have hm_mul : (m : ℤ) ≤ (m : ℤ) * (lcmWeight p : ℤ) := by
    have hm_nn : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m; nlinarith
  let w : StringGroup p := m • StringGroup.canonical p - y
  have hdeg_w : N ≤ StringGroup.degree p w := by
    dsimp [w]; rw [map_sub, map_nsmul, StringGroup.degree_canonical, nsmul_eq_mul]; linarith
  have hmem_shift : gen p lam 0 ^ (m * p 0) ∈ (shiftedInternalGrading p lam y).piece w := by
    rw [shiftedInternalGrading_piece, add_sub_cancel]
    exact gen_zero_pow_mul_mem_piece_nsmul_canonical p lam m
  have hmem_coarsen : gen p lam 0 ^ (m * p 0) ∈
      (coarsenedLineObj p lam y).grading.piece (StringGroup.degree p w) := by
    rw [TauCeti.InternalGrading.coarsen_piece]
    exact TauCeti.mem_coarsenGrading_of_mem (StringGroup.degree p) hmem_shift
  exact gen_zero_pow_mul_ne_zero hp lam m
    (TauCeti.GradedModuleCat.eq_zero_of_mem_piece_of_le hN hdeg_w hmem_coarsen)

/-- Over any nontrivial commutative ring `k` and positive weights `0 < p i`, every coarsened
shifted line bundle `coarsenedLineObj p lam y` projects to a nonzero object in
`Tail (intPiece p lam)`. -/
theorem not_isZero_tailQ_coarsenedLineObj {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    [Nontrivial k] (lam : Fin n → k) (y : StringGroup p) :
    ¬ IsZero
      ((TauCeti.GradedModuleCat.tailQ (intPiece p lam)).obj (coarsenedLineObj p lam y)) := by
  rw [TauCeti.GradedModuleCat.isZero_tailQ_obj_iff]
  exact not_isRightBounded_coarsenedLineObj hp lam y

/-- Over any nontrivial commutative ring `k` and positive weights `0 < p i`,
`regular (𝒜 := intPiece p lam)` is not right-bounded. -/
theorem not_isRightBounded_regular {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) :
    ¬ TauCeti.GradedModuleCat.isRightBounded (intPiece p lam)
        (TauCeti.GradedModuleCat.regular (𝒜 := intPiece p lam)) := fun hreg ↦
  not_isRightBounded_coarsenedLineObj hp lam 0
    ((TauCeti.GradedModuleCat.isRightBounded (intPiece p lam)).prop_of_iso
      (coarsenedLineObjZeroIso p lam).symm hreg)

/-- Over any nontrivial commutative ring `k` and positive weights `0 < p i`,
`regular (𝒜 := intPiece p lam)` is not tail-torsion. -/
theorem not_isTailTorsion_regular {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) :
    ¬ (TauCeti.GradedModuleCat.regular (𝒜 := intPiece p lam)).IsTailTorsion := by
  intro hT; rw [TauCeti.GradedModuleCat.isTailTorsion_iff] at hT
  obtain ⟨N, hN⟩ := hT (1 : WeightedCoordAlg p lam)
  let m : ℕ := (max 0 N).toNat
  have hm_ge : N ≤ (m : ℤ) := by
    rw [show (m : ℤ) = max 0 N from Int.toNat_of_nonneg (le_max_left _ _)]
    exact le_max_right _ _
  have hlcm_ge : (1 : ℤ) ≤ (lcmWeight p : ℤ) := by exact_mod_cast lcmWeight_pos hp
  have hd_ge : N ≤ (m : ℤ) * (lcmWeight p : ℤ) := by
    have hm_nn : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m; nlinarith
  have hmem : gen p lam 0 ^ (m * p 0) ∈ intPiece p lam ((m : ℤ) * (lcmWeight p : ℤ)) := by
    have hp_mem := gen_zero_pow_mul_mem_piece_nsmul_canonical p lam m
    have hdeg : StringGroup.degree p (m • StringGroup.canonical p) =
        (m : ℤ) * (lcmWeight p : ℤ) := by
      rw [map_nsmul, StringGroup.degree_canonical, nsmul_eq_mul]
    exact hdeg ▸ mem_intPiece_of_mem_piece p lam hp_mem
  have hkill := hN ((m : ℤ) * (lcmWeight p : ℤ)) hd_ge (gen p lam 0 ^ (m * p 0)) hmem
  rw [smul_eq_mul, mul_one] at hkill
  exact gen_zero_pow_mul_ne_zero hp lam m hkill

/-- Over any nontrivial commutative ring `k` and positive weights `0 < p i`,
`regular (𝒜 := intPiece p lam)` defines a nonzero object in `Tail (intPiece p lam)`. -/
theorem not_isZero_tailQ_regular {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) :
    ¬ IsZero
      ((TauCeti.GradedModuleCat.tailQ (intPiece p lam)).obj
        (TauCeti.GradedModuleCat.regular (𝒜 := intPiece p lam))) := by
  rw [TauCeti.GradedModuleCat.isZero_tailQ_obj_iff]
  exact not_isRightBounded_regular hp lam

/-- Over any nontrivial commutative ring `k` and positive weights `0 < p i`, the Artin–Zhang Serre
quotient separates the augmentation module from the regular module: `augModule p lam` is nonzero in
`GradedModuleCat` yet zero in `Tail`, whereas `regular` is nonzero in `Tail`. -/
theorem serre_quotient_separation {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) :
    ¬ IsZero (augModule p lam) ∧
      IsZero ((TauCeti.GradedModuleCat.tailQ (intPiece p lam)).obj (augModule p lam)) ∧
      ¬ IsZero
        ((TauCeti.GradedModuleCat.tailQ (intPiece p lam)).obj
          (TauCeti.GradedModuleCat.regular (𝒜 := intPiece p lam))) :=
  ⟨not_isZero_augModule hp lam, isZero_tailQ_augModule p lam, not_isZero_tailQ_regular hp lam⟩

end ArtinZhangSerreQuotient

section Witnesses

/-- Concrete Serre-quotient separation witness over `ℚ` for $\mathbf{p} = (2, 2, 3)$:
`augModule` is nonzero in `GradedModuleCat` yet zero in `Tail`, whereas `regular` is nonzero in
`Tail`. -/
theorem serre_quotient_separation_two_two_three_rat :
    ¬ CategoryTheory.Limits.IsZero (augModule ![2, 2, 3] (![1] : Fin 1 → ℚ)) ∧
      CategoryTheory.Limits.IsZero
        ((TauCeti.GradedModuleCat.tailQ (intPiece ![2, 2, 3] (![1] : Fin 1 → ℚ))).obj
          (augModule ![2, 2, 3] (![1] : Fin 1 → ℚ))) ∧
      ¬ CategoryTheory.Limits.IsZero
        ((TauCeti.GradedModuleCat.tailQ (intPiece ![2, 2, 3] (![1] : Fin 1 → ℚ))).obj
          (TauCeti.GradedModuleCat.regular
            (𝒜 := intPiece ![2, 2, 3] (![1] : Fin 1 → ℚ)))) :=
  serre_quotient_separation (p := ![2, 2, 3]) (by decide) (![1] : Fin 1 → ℚ)

end Witnesses

end WeightedCoordAlg

end AlgebraicGeometry
