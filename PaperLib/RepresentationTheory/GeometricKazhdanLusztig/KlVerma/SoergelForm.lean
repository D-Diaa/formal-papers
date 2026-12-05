/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelSupport

/-!
# Left Specialization and Invariant Bilinear Forms on Soergel Bimodules

This file constructs left specialization and graded `(R, R)`-invariant `R`-valued bilinear forms
on graded `(R, R)`-bimodules:

* **Augmentation ideal and left specialization**: `soergelAugIdeal F N`, `leftAugSub B`, and
  `leftSpec B := B ⧸ leftAugSub B`, equipped with its internal `ℤ`-grading `leftSpecGrading B`,
  right `R`-action `leftSpecRsmul B`, functoriality `leftSpecMap`, and `F`-basis descent from
  graded free `R`-bases (`leftSpecBasis`).
* **Explicit identifications**: `leftSpecRegularEquiv` for `regularBimodule F N` and
  `leftSpecFrobRightEquiv` for `frobTensorRight P B i`, together with the explicit formula for
  right multiplication by `SymmetricAlgebra.ι F N y`.
* **Invariant `R`-valued bilinear forms**: `InvariantForm B`, descent to a degree-`0` symmetric
  bilinear form `specBilin` on `leftSpec B`, canonical forms on `regularBimodule`,
  `frobTensorRight`, and `bottSamelson`, plus pullback/scaling/direct sum.
-/

@[expose] public section

namespace SoergelBimodule

open CategoryTheory RootPairing TauCeti
open LinearMap (BilinForm)
open scoped DirectSum

universe uι uF uM uN

/-! ### Augmentation Ideal and Left Specialization -/

section LeftSpec

variable (F : Type uF) (N : Type uN) [Field F] [AddCommGroup N] [Module F N]

/-- The augmentation ideal `R_+ := ker (soergelAug F N)` of `R = Sym(N)`. -/
noncomputable def soergelAugIdeal : Ideal (soergelRing F N) :=
  RingHom.ker (soergelAug F N).toRingHom

variable {F N}

@[simp]
theorem mem_soergelAugIdeal_iff {r : soergelRing F N} :
    r ∈ soergelAugIdeal F N ↔ soergelAug F N r = 0 := Iff.rfl

theorem mem_soergelAugIdeal_of_pos {k : ℤ} (hk : 0 < k) {r : soergelRing F N}
    (hr : r ∈ soergelGrading F N k) : r ∈ soergelAugIdeal F N :=
  soergelAug_eq_zero_of_pos F N hk hr

theorem ι_mem_soergelAugIdeal (y : N) : SymmetricAlgebra.ι F N y ∈ soergelAugIdeal F N :=
  mem_soergelAugIdeal_of_pos (by norm_num : (0 : ℤ) < 2) (ι_mem_soergelGrading_two F N y)

theorem sub_algebraMap_soergelAug_mem (r : soergelRing F N) :
    r - algebraMap F (soergelRing F N) (soergelAug F N r) ∈ soergelAugIdeal F N := by
  rw [mem_soergelAugIdeal_iff, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, sub_self]

theorem soergelAug_eq_comp_zero (r : soergelRing F N) :
    soergelAug F N r =
      soergelAug F N (DirectSum.decompose (soergelInternalGrading F N).piece r 0 :
        soergelRing F N) := by
  classical
  have hkill : ∀ k : ℤ, k ≠ 0 →
      soergelAug F N (DirectSum.decompose (soergelInternalGrading F N).piece r k :
        soergelRing F N) = 0 := fun k hk ↦ by
    have hmem : (DirectSum.decompose (soergelInternalGrading F N).piece r k :
        soergelRing F N) ∈ soergelGrading F N k := by
      rw [← soergelInternalGrading_piece]
      exact (DirectSum.decompose (soergelInternalGrading F N).piece r k).2
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · rw [soergelGrading_eq_bot_of_neg F N hneg, Submodule.mem_bot] at hmem
      rw [hmem, map_zero]
    · exact soergelAug_eq_zero_of_pos F N hpos hmem
  conv_lhs => rw [← DirectSum.sum_support_decompose (soergelInternalGrading F N).piece r]
  rw [map_sum]
  by_cases h0 : (0 : ℤ) ∈ (DirectSum.decompose (soergelInternalGrading F N).piece r).support
  · exact Finset.sum_eq_single 0 (fun k _ hk ↦ hkill k hk) (fun h ↦ absurd h0 h)
  · have hz : DirectSum.decompose (soergelInternalGrading F N).piece r 0 = 0 := by
      simpa [DFinsupp.mem_support_iff] using h0
    rw [hz, Submodule.coe_zero, map_zero]
    exact Finset.sum_eq_zero fun k hk ↦ hkill k fun h ↦ h0 (h ▸ hk)

theorem decompose_zero_eq_zero_of_mem_soergelAugIdeal {r : soergelRing F N}
    (hr : r ∈ soergelAugIdeal F N) :
    (DirectSum.decompose (soergelInternalGrading F N).piece r 0 : soergelRing F N) = 0 := by
  have hmem : (DirectSum.decompose (soergelInternalGrading F N).piece r 0 : soergelRing F N) ∈
      soergelGrading F N 0 := by
    rw [← soergelInternalGrading_piece]
    exact (DirectSum.decompose (soergelInternalGrading F N).piece r 0).2
  have haug : soergelAug F N
      (DirectSum.decompose (soergelInternalGrading F N).piece r 0 : soergelRing F N) = 0 := by
    rw [← soergelAug_eq_comp_zero]; exact hr
  rw [← algebraMap_soergelAug_of_mem_zero F N hmem, haug, map_zero]

theorem soergelAugIdeal_isHomogeneous :
    DirectSum.SetLike.IsHomogeneous (soergelInternalGrading F N).piece
      (soergelAugIdeal F N).toAddSubmonoid := by
  intro k r hr
  change (DirectSum.decompose (soergelInternalGrading F N).piece r k : soergelRing F N) ∈
    soergelAugIdeal F N
  have hmem : (DirectSum.decompose (soergelInternalGrading F N).piece r k : soergelRing F N) ∈
      soergelGrading F N k := by
    rw [← soergelInternalGrading_piece]
    exact (DirectSum.decompose (soergelInternalGrading F N).piece r k).2
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · rw [soergelGrading_eq_bot_of_neg F N hneg, Submodule.mem_bot] at hmem
    rw [hmem]; exact Ideal.zero_mem _
  · rw [decompose_zero_eq_zero_of_mem_soergelAugIdeal hr]; exact Ideal.zero_mem _
  · exact mem_soergelAugIdeal_of_pos hpos hmem

/-- The `F`-submodule `R_+ · B ⊆ B` killed by left specialization. -/
def leftAugSub (B : GradedRBimodule F N) : Submodule F B :=
  Submodule.span F {b : B | ∃ r ∈ soergelAugIdeal F N, ∃ x : B, b = B.lsmul r x}

theorem mem_leftAugSub_lsmul {B : GradedRBimodule F N} {r : soergelRing F N}
    (hr : r ∈ soergelAugIdeal F N) (x : B) : B.lsmul r x ∈ leftAugSub B :=
  Submodule.subset_span ⟨r, hr, x, rfl⟩

theorem leftAugSub_lsmul_mem {B : GradedRBimodule F N} (s : soergelRing F N) {b : B}
    (hb : b ∈ leftAugSub B) : B.lsmul s b ∈ leftAugSub B := by
  induction hb using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨r, hr, x, rfl⟩
    rw [← B.lsmul_mul]
    exact mem_leftAugSub_lsmul (Ideal.mul_mem_left _ s hr) x
  | zero => rw [B.lsmul_zero_right]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [B.lsmul_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih =>
    rw [← B.lsmul_algebraMap' c, ← B.lsmul_mul, mul_comm, B.lsmul_mul, B.lsmul_algebraMap']
    exact Submodule.smul_mem _ c ih

theorem leftAugSub_rsmul_mem {B : GradedRBimodule F N} (s : soergelRing F N) {b : B}
    (hb : b ∈ leftAugSub B) : B.rsmul b s ∈ leftAugSub B := by
  induction hb using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨r, hr, x, rfl⟩
    rw [← B.lsmul_rsmul_comm]
    exact mem_leftAugSub_lsmul hr (B.rsmul x s)
  | zero => rw [B.rsmul_zero_left]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [B.rsmul_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih =>
    rw [← B.rsmul_algebraMap' c, ← B.rsmul_mul, mul_comm, B.rsmul_mul, B.rsmul_algebraMap']
    exact Submodule.smul_mem _ c ih

theorem map_mem_leftAugSub {B C : GradedRBimodule F N} (f : B ⟶ C) {b : B}
    (hb : b ∈ leftAugSub B) : f b ∈ leftAugSub C := by
  induction hb using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨r, hr, x, rfl⟩
    rw [f.map_lsmul]; exact mem_leftAugSub_lsmul hr (f x)
  | zero => rw [f.map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [f.map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [f.map_smul]; exact Submodule.smul_mem _ c ih

/-- Helper: `DirectSum.decompose` commutes with finite sums. -/
theorem decompose_finset_sum_val {V : Type*} [AddCommGroup V] [Module F V]
    (g : TauCeti.InternalGrading F V ℤ) {α : Type} (s : Finset α) (u : α → V) (k : ℤ) :
    (DirectSum.decompose g.piece (∑ a ∈ s, u a) k : V) =
      ∑ a ∈ s, (DirectSum.decompose g.piece (u a) k : V) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

theorem leftAugSub_isHomogeneous (B : GradedRBimodule F N) :
    DirectSum.SetLike.IsHomogeneous B.grading.piece (leftAugSub B) := by
  classical
  intro k b hb
  induction hb using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨r, hr, x, rfl⟩
    have hrsum := DirectSum.sum_support_decompose (soergelInternalGrading F N).piece r
    have hxsum := DirectSum.sum_support_decompose B.grading.piece x
    have hdecomp : B.lsmul r x =
        ∑ p ∈ (DirectSum.decompose (soergelInternalGrading F N).piece r).support,
          ∑ q ∈ (DirectSum.decompose B.grading.piece x).support,
            B.lsmul (DirectSum.decompose (soergelInternalGrading F N).piece r p : soergelRing F N)
              (DirectSum.decompose B.grading.piece x q : B) := by
      conv_lhs => rw [← hrsum, ← hxsum]
      have h1 : ∀ (s : Finset ℤ) (g : ℤ → soergelRing F N) (z : B),
          B.lsmul (∑ p ∈ s, g p) z = ∑ p ∈ s, B.lsmul (g p) z := fun s g z ↦ by
        induction s using Finset.induction_on with
        | empty => simp [B.lsmul_zero]
        | insert a s ha ih => simp [Finset.sum_insert ha, B.add_lsmul, ih]
      have h2 : ∀ (t : Finset ℤ) (a : soergelRing F N) (h : ℤ → B),
          B.lsmul a (∑ q ∈ t, h q) = ∑ q ∈ t, B.lsmul a (h q) := fun t a h ↦ by
        induction t using Finset.induction_on with
        | empty => simp [B.lsmul_zero_right]
        | insert c t hc ih => simp [Finset.sum_insert hc, B.lsmul_add, ih]
      rw [h1]; exact Finset.sum_congr rfl fun p _ ↦ h2 _ _ _
    rw [hdecomp, decompose_finset_sum_val B.grading]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [decompose_finset_sum_val B.grading]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    have hmem_pq : B.lsmul
        (DirectSum.decompose (soergelInternalGrading F N).piece r p : soergelRing F N)
        (DirectSum.decompose B.grading.piece x q : B) ∈ B.grading.piece (p + q) := by
      refine B.lsmul_mem ?_ (DirectSum.decompose B.grading.piece x q).2
      rw [← soergelInternalGrading_piece]
      exact (DirectSum.decompose (soergelInternalGrading F N).piece r p).2
    by_cases hpq : p + q = k
    · subst hpq
      rw [DirectSum.decompose_of_mem_same B.grading.piece hmem_pq]
      exact mem_leftAugSub_lsmul (soergelAugIdeal_isHomogeneous p hr) _
    · rw [DirectSum.decompose_of_mem_ne B.grading.piece hmem_pq hpq]
      exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih =>
    rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul]
    exact Submodule.smul_mem _ c ih

/-- Left specialization `F ⊗_R B := B ⧸ (R_+ · B)` of a graded `(R, R)`-bimodule `B`. -/
abbrev leftSpec (B : GradedRBimodule F N) : Type (max uF uN) := B ⧸ leftAugSub B

/-- The induced internal `ℤ`-grading on `leftSpec B`. -/
noncomputable def leftSpecGrading (B : GradedRBimodule F N) :
    TauCeti.InternalGrading F (leftSpec B) ℤ :=
  B.grading.quotient (leftAugSub B) (leftAugSub_isHomogeneous B)

/-- Canonical quotient projection `B →ₗ[F] leftSpec B`. -/
def leftSpecMk (B : GradedRBimodule F N) : B →ₗ[F] leftSpec B :=
  (leftAugSub B).mkQ

theorem leftSpecMk_surjective (B : GradedRBimodule F N) : Function.Surjective (leftSpecMk B) :=
  Submodule.mkQ_surjective _

theorem leftSpecMk_eq_zero_iff {B : GradedRBimodule F N} {x : B} :
    leftSpecMk B x = 0 ↔ x ∈ leftAugSub B := Submodule.Quotient.mk_eq_zero _

theorem leftSpecMk_lsmul_eq_smul {B : GradedRBimodule F N} (r : soergelRing F N) (x : B) :
    leftSpecMk B (B.lsmul r x) = soergelAug F N r • leftSpecMk B x := by
  have hsub : B.lsmul (r - algebraMap F (soergelRing F N) (soergelAug F N r)) x =
      B.lsmul r x - soergelAug F N r • x :=
    eq_sub_of_add_eq <| by
      rw [← B.lsmul_algebraMap' (soergelAug F N r) x, ← B.add_lsmul, sub_add_cancel]
  have h0 : leftSpecMk B (B.lsmul r x - soergelAug F N r • x) = 0 :=
    leftSpecMk_eq_zero_iff.mpr (hsub ▸ mem_leftAugSub_lsmul (sub_algebraMap_soergelAug_mem r) x)
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0

theorem mem_leftSpecGrading_piece_iff {B : GradedRBimodule F N} {k : ℤ} {v : leftSpec B} :
    v ∈ (leftSpecGrading B).piece k ↔ ∃ x ∈ B.piece k, leftSpecMk B x = v := by
  change v ∈ (B.grading.quotient (leftAugSub B) (leftAugSub_isHomogeneous B)).piece k ↔ _
  rw [TauCeti.InternalGrading.quotient_piece]
  exact Iff.rfl

theorem leftSpecMk_mem_piece {B : GradedRBimodule F N} {k : ℤ} {x : B} (hx : x ∈ B.piece k) :
    leftSpecMk B x ∈ (leftSpecGrading B).piece k :=
  mem_leftSpecGrading_piece_iff.mpr ⟨x, hx, rfl⟩

/-- Right multiplication by `r ∈ R` descended to an `F`-linear endomorphism of `leftSpec B`. -/
def leftSpecRsmul (B : GradedRBimodule F N) (r : soergelRing F N) :
    leftSpec B →ₗ[F] leftSpec B :=
  Submodule.mapQ (leftAugSub B) (leftAugSub B) (B.rsmulLinear r)
    fun _ hx ↦ leftAugSub_rsmul_mem r hx

@[simp]
theorem leftSpecRsmul_mk (B : GradedRBimodule F N) (r : soergelRing F N) (x : B) :
    leftSpecRsmul B r (leftSpecMk B x) = leftSpecMk B (B.rsmul x r) := rfl

theorem leftSpecRsmul_one (B : GradedRBimodule F N) :
    leftSpecRsmul B 1 = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_; obtain ⟨a, rfl⟩ := leftSpecMk_surjective B v
  simp [B.rsmul_one]

theorem leftSpecRsmul_mul (B : GradedRBimodule F N) (r s : soergelRing F N) :
    leftSpecRsmul B (r * s) = (leftSpecRsmul B s).comp (leftSpecRsmul B r) := by
  refine LinearMap.ext fun v ↦ ?_; obtain ⟨a, rfl⟩ := leftSpecMk_surjective B v
  simp [B.rsmul_mul]

theorem leftSpecRsmul_add (B : GradedRBimodule F N) (r s : soergelRing F N) :
    leftSpecRsmul B (r + s) = leftSpecRsmul B r + leftSpecRsmul B s := by
  refine LinearMap.ext fun v ↦ ?_; obtain ⟨a, rfl⟩ := leftSpecMk_surjective B v
  simp [B.add_rsmul]

theorem leftSpecRsmul_smul (B : GradedRBimodule F N) (c : F) (r : soergelRing F N) :
    leftSpecRsmul B (c • r) = c • leftSpecRsmul B r := by
  refine LinearMap.ext fun v ↦ ?_; obtain ⟨a, rfl⟩ := leftSpecMk_surjective B v
  rw [leftSpecRsmul_mk, LinearMap.smul_apply, leftSpecRsmul_mk, Algebra.smul_def, mul_comm,
    B.rsmul_mul, B.rsmul_algebraMap', map_smul]

theorem leftSpecRsmul_algebraMap (B : GradedRBimodule F N) (c : F) :
    leftSpecRsmul B (algebraMap F (soergelRing F N) c) = c • LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_; obtain ⟨a, rfl⟩ := leftSpecMk_surjective B v
  simp [B.rsmul_algebraMap']

theorem leftSpecRsmul_mem_piece {B : GradedRBimodule F N} {p q : ℤ} {r : soergelRing F N}
    {v : leftSpec B} (hr : r ∈ soergelGrading F N p) (hv : v ∈ (leftSpecGrading B).piece q) :
    leftSpecRsmul B r v ∈ (leftSpecGrading B).piece (q + p) := by
  obtain ⟨x, hx, rfl⟩ := mem_leftSpecGrading_piece_iff.mp hv
  exact leftSpecMk_mem_piece (B.rsmul_mem hr hx)

/-- Functoriality of `leftSpec` on degree-`0` bimodule morphisms. -/
def leftSpecMap {B C : GradedRBimodule F N} (f : B ⟶ C) : leftSpec B →ₗ[F] leftSpec C :=
  Submodule.mapQ (leftAugSub B) (leftAugSub C) f.toLinearMap
    fun _ hx ↦ map_mem_leftAugSub f hx

@[simp]
theorem leftSpecMap_mk {B C : GradedRBimodule F N} (f : B ⟶ C) (x : B) :
    leftSpecMap f (leftSpecMk B x) = leftSpecMk C (f x) := rfl

@[simp]
theorem leftSpecMap_id (B : GradedRBimodule F N) : leftSpecMap (𝟙 B) = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_; obtain ⟨a, rfl⟩ := leftSpecMk_surjective B v; rfl

@[simp]
theorem leftSpecMap_comp {B C D : GradedRBimodule F N} (f : B ⟶ C) (g : C ⟶ D) :
    leftSpecMap (f ≫ g) = (leftSpecMap g).comp (leftSpecMap f) := by
  refine LinearMap.ext fun v ↦ ?_; obtain ⟨a, rfl⟩ := leftSpecMk_surjective B v; rfl

theorem leftSpecMap_rsmul {B C : GradedRBimodule F N} (f : B ⟶ C) (r : soergelRing F N)
    (v : leftSpec B) :
    leftSpecMap f (leftSpecRsmul B r v) = leftSpecRsmul C r (leftSpecMap f v) := by
  obtain ⟨a, rfl⟩ := leftSpecMk_surjective B v
  simp [f.map_rsmul]

theorem leftSpecMap_mem_piece {B C : GradedRBimodule F N} (f : B ⟶ C) {k : ℤ} {v : leftSpec B}
    (hv : v ∈ (leftSpecGrading B).piece k) :
    leftSpecMap f v ∈ (leftSpecGrading C).piece k := by
  obtain ⟨a, ha, rfl⟩ := mem_leftSpecGrading_piece_iff.mp hv
  exact leftSpecMk_mem_piece (f.map_piece ha)

/-- Linear equivalence on `leftSpec` induced by a bimodule isomorphism `B ≅ C`. -/
def leftSpecEquiv {B C : GradedRBimodule F N} (e : B ≅ C) : leftSpec B ≃ₗ[F] leftSpec C :=
  LinearEquiv.ofLinearMap (leftSpecMap e.hom) (leftSpecMap e.inv)
    (by rw [← leftSpecMap_comp, e.inv_hom_id, leftSpecMap_id])
    (by rw [← leftSpecMap_comp, e.hom_inv_id, leftSpecMap_id])

@[simp]
theorem leftSpecEquiv_mk {B C : GradedRBimodule F N} (e : B ≅ C) (x : B) :
    leftSpecEquiv e (leftSpecMk B x) = leftSpecMk C (e.hom x) := rfl

theorem leftSpecEquiv_mem_piece_iff {B C : GradedRBimodule F N} (e : B ≅ C) (k : ℤ)
    (v : leftSpec B) :
    leftSpecEquiv e v ∈ (leftSpecGrading C).piece k ↔ v ∈ (leftSpecGrading B).piece k :=
  ⟨fun h ↦ by
    have h' := leftSpecMap_mem_piece e.inv h
    have hinv : leftSpecMap e.inv (leftSpecEquiv e v) = v := by
      change (leftSpecMap e.inv).comp (leftSpecMap e.hom) v = v
      rw [← leftSpecMap_comp, e.hom_inv_id, leftSpecMap_id, LinearMap.id_apply]
    rwa [hinv] at h',
   fun h ↦ leftSpecMap_mem_piece e.hom h⟩

/-! ### Basis Descent from Graded Free Left `R`-Modules -/

/-- View an element of `GradedRModule.ofBimodule B` as an element of `B`. -/
def ofBimoduleTo {B : GradedRBimodule F N} (x : GradedRModule.ofBimodule B) : B := x

/-- View an element of `B` as an element of `GradedRModule.ofBimodule B`. -/
def toOfBimodule {B : GradedRBimodule F N} (x : B) : GradedRModule.ofBimodule B := x

theorem soergelAug_repr_eq_zero_of_mem_leftAugSub {B : GradedRBimodule F N} {n : ℕ}
    (b : Module.Basis (Fin n) (soergelRing F N) (GradedRModule.ofBimodule B))
    {x : B} (hx : x ∈ leftAugSub B) (i : Fin n) :
    soergelAug F N (b.repr (toOfBimodule x) i) = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨r, hr, z, rfl⟩
    have hr0 : soergelAug F N r = 0 := mem_soergelAugIdeal_iff.mp hr
    have hsmul : b.repr (toOfBimodule (B.lsmul r z)) i = r * b.repr (toOfBimodule z) i := by
      change b.repr (r • toOfBimodule z) i = _
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hsmul, map_mul, hr0, zero_mul]
  | zero =>
    change soergelAug F N (b.repr (0 : GradedRModule.ofBimodule B) i) = 0
    rw [map_zero, Finsupp.zero_apply, map_zero]
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    change soergelAug F N (b.repr (toOfBimodule x₁ + toOfBimodule x₂) i) = 0
    rw [map_add, Finsupp.add_apply, map_add, ih₁, ih₂, add_zero]
  | smul c y _ ih =>
    have hsmul : b.repr (toOfBimodule (c • y)) i =
        algebraMap F (soergelRing F N) c * b.repr (toOfBimodule y) i := by
      rw [← B.lsmul_algebraMap' c y]
      change b.repr (algebraMap F (soergelRing F N) c • toOfBimodule y) i = _
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hsmul, map_mul, ih, mul_zero]

/-- Descent of a finite `R`-basis of `GradedRModule.ofBimodule B` to an `F`-basis of
`leftSpec B`. -/
noncomputable def leftSpecBasis {B : GradedRBimodule F N} {n : ℕ}
    (b : Module.Basis (Fin n) (soergelRing F N) (GradedRModule.ofBimodule B)) :
    Module.Basis (Fin n) F (leftSpec B) :=
  Module.Basis.mk
    (v := fun i ↦ leftSpecMk B (ofBimoduleTo (b i)))
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      let sB : B := ∑ j : Fin n, c j • ofBimoduleTo (b j)
      have hmem : sB ∈ leftAugSub B := by
        rw [← leftSpecMk_eq_zero_iff]
        dsimp only [sB]; rw [map_sum]
        simpa [map_smul] using hc
      have h0 := soergelAug_repr_eq_zero_of_mem_leftAugSub b hmem i
      have hsum : toOfBimodule sB =
          ∑ j : Fin n, (algebraMap F (soergelRing F N) (c j)) • b j := by
        change (∑ j : Fin n, c j • ofBimoduleTo (b j)) =
          ∑ j : Fin n, B.lsmul (algebraMap F (soergelRing F N) (c j)) (ofBimoduleTo (b j))
        exact Finset.sum_congr rfl fun j _ ↦ (B.lsmul_algebraMap' (c j) (ofBimoduleTo (b j))).symm
      have hrepr : b.repr (toOfBimodule sB) i = algebraMap F (soergelRing F N) (c i) := by
        rw [hsum, map_sum, Finset.sum_apply', Finset.sum_eq_single i]
        · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_same, mul_one]
        · intro j _ hji
          rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_of_ne (Ne.symm hji), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hrepr, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h0
      exact h0)
    (by
      rw [top_le_iff, eq_top_iff]
      intro v _
      obtain ⟨x, rfl⟩ := leftSpecMk_surjective B v
      have hx : x = ∑ i : Fin n, B.lsmul (b.repr (toOfBimodule x) i) (ofBimoduleTo (b i)) :=
        (b.sum_repr (toOfBimodule x)).symm
      rw [hx, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [leftSpecMk_lsmul_eq_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

@[simp]
theorem leftSpecBasis_apply {B : GradedRBimodule F N} {n : ℕ}
    (b : Module.Basis (Fin n) (soergelRing F N) (GradedRModule.ofBimodule B)) (i : Fin n) :
    leftSpecBasis b i = leftSpecMk B (ofBimoduleTo (b i)) := by
  simp [leftSpecBasis]

theorem leftSpecBasis_repr {B : GradedRBimodule F N} {n : ℕ}
    (b : Module.Basis (Fin n) (soergelRing F N) (GradedRModule.ofBimodule B)) (x : B) (i : Fin n) :
    (leftSpecBasis b).repr (leftSpecMk B x) i = soergelAug F N (b.repr (toOfBimodule x) i) := by
  have hsum : x = ∑ j : Fin n, B.lsmul (b.repr (toOfBimodule x) j) (ofBimoduleTo (b j)) :=
    (b.sum_repr (toOfBimodule x)).symm
  have hx : leftSpecMk B x =
      ∑ j : Fin n, soergelAug F N (b.repr (toOfBimodule x) j) • leftSpecBasis b j := by
    conv_lhs => rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [leftSpecMk_lsmul_eq_smul, leftSpecBasis_apply]
  rw [hx, map_sum, Finset.sum_apply', Finset.sum_eq_single i]
  · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same, mul_one]
  · intro j _ hji
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_eq_of_ne (Ne.symm hji), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem finiteDimensional_leftSpec_of_isGradedFree {B : GradedRBimodule F N}
    (hB : (GradedRModule.ofBimodule B).IsGradedFree) : FiniteDimensional F (leftSpec B) := by
  obtain ⟨_, _, b, _⟩ := hB
  exact Module.Finite.of_basis (leftSpecBasis b)

theorem IsSoergelBimodule.finiteDimensional_leftSpec {ι : Type uι} {M : Type uM}
    [AddCommGroup M] [Module F M] [CharZero F] {P : RootPairing ι F M N} {b : P.Base}
    {B : GradedRBimodule F N} (hB : IsSoergelBimodule P b B) :
    FiniteDimensional F (leftSpec B) :=
  finiteDimensional_leftSpec_of_isGradedFree (isGradedFree_of_isSoergelBimodule P hB)

theorem mem_leftSpecGrading_piece_iff_basis {B : GradedRBimodule F N} {n : ℕ} {d : Fin n → ℤ}
    (b : Module.Basis (Fin n) (soergelRing F N) (GradedRModule.ofBimodule B))
    (hb : ∀ i, b i ∈ (GradedRModule.ofBimodule B).piece (d i)) (k : ℤ) (v : leftSpec B) :
    v ∈ (leftSpecGrading B).piece k ↔ ∀ i : Fin n, d i ≠ k → (leftSpecBasis b).repr v i = 0 := by
  obtain ⟨x, rfl⟩ := leftSpecMk_surjective B v
  constructor
  · intro hv i hdi
    obtain ⟨y, hy, hyx⟩ := mem_leftSpecGrading_piece_iff.mp hv
    rw [← hyx, leftSpecBasis_repr]
    have hrep :=
      (GradedRModule.mem_piece_iff_repr (M := GradedRModule.ofBimodule B) b hb k
        (toOfBimodule y)).mp hy i
    rcases lt_or_gt_of_ne hdi with hlt | hgt
    · exact soergelAug_eq_zero_of_pos F N (by omega) hrep
    · rw [soergelGrading_eq_bot_of_neg F N (by omega), Submodule.mem_bot] at hrep
      rw [hrep, map_zero]
  · intro h0
    let y : B := ∑ i : Fin n, ((leftSpecBasis b).repr (leftSpecMk B x) i) • ofBimoduleTo (b i)
    have hyk : y ∈ B.piece k := by
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hdi : d i = k
      · rw [← hdi]; exact Submodule.smul_mem _ _ (hb i)
      · rw [h0 i hdi, zero_smul]; exact Submodule.zero_mem _
    have hyx : leftSpecMk B y = leftSpecMk B x := by
      apply (leftSpecBasis b).repr.injective
      ext j
      have hy' : leftSpecMk B y =
          ∑ i : Fin n, ((leftSpecBasis b).repr (leftSpecMk B x) i) • leftSpecBasis b i := by
        dsimp only [y]; rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, leftSpecBasis_apply]
      rw [hy', map_sum, Finset.sum_apply', Finset.sum_eq_single j]
      · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same, mul_one]
      · intro i _ hij
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_of_ne (Ne.symm hij), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact mem_leftSpecGrading_piece_iff.mpr ⟨y, hyk, hyx⟩

theorem finrank_leftSpecGrading_piece_eq_card {B : GradedRBimodule F N} {n : ℕ} {d : Fin n → ℤ}
    (b : Module.Basis (Fin n) (soergelRing F N) (GradedRModule.ofBimodule B))
    (hb : ∀ i, b i ∈ (GradedRModule.ofBimodule B).piece (d i)) (k : ℤ) :
    Module.finrank F ((leftSpecGrading B).piece k) =
      (Finset.univ.filter fun i : Fin n ↦ d i = k).card := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ d i = k
  let e : ((leftSpecGrading B).piece k) ≃ₗ[F] (S → F) :=
    { toFun := fun v j ↦ (leftSpecBasis b).repr v.1 j.1
      invFun := fun f ↦
        ⟨∑ j : S, f j • leftSpecBasis b j.1,
         (mem_leftSpecGrading_piece_iff_basis b hb k _).mpr fun i hi ↦ by
          rw [map_sum, Finset.sum_apply']
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : j.1 ≠ i := fun h ↦ hi (h ▸ (Finset.mem_filter.mp j.2).2)
          rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]⟩
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp
      left_inv := fun v ↦ Subtype.ext <| (leftSpecBasis b).repr.injective <| by
        ext i; dsimp only
        rw [map_sum, Finset.sum_apply']
        by_cases hi : i ∈ S
        · rw [Finset.sum_eq_single ⟨i, hi⟩]
          · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
              Finsupp.single_eq_same, mul_one]
          · intro j _ hji
            have hne : j.1 ≠ i := fun h ↦ hji (Subtype.ext h)
            rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
              Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hdi : d i ≠ k := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [(mem_leftSpecGrading_piece_iff_basis b hb k v.1).mp v.2 i hdi]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : j.1 ≠ i := fun h ↦ hi (h ▸ j.2)
          rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩; dsimp only
        rw [map_sum, Finset.sum_apply', Finset.sum_eq_single ⟨i, hi⟩]
        · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_same, mul_one]
        · intro j _ hji
          have hne : j.1 ≠ i := fun h ↦ hji (Subtype.ext h)
          rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-! ### Explicit Left Specialization of `regularBimodule` and `frobTensorRight` -/

/-- View an element of `regularBimodule F N` as an element of `soergelRing F N`. -/
def regToRing (r : regularBimodule F N) : soergelRing F N := r

/-- View an element of `soergelRing F N` as an element of `regularBimodule F N`. -/
def ringToReg (r : soergelRing F N) : regularBimodule F N := r

@[simp] theorem regToRing_ringToReg (r : soergelRing F N) : regToRing (ringToReg r) = r := rfl

@[simp] theorem ringToReg_regToRing (r : regularBimodule F N) : ringToReg (regToRing r) = r := rfl

theorem ringToReg_add (r s : soergelRing F N) :
    ringToReg (r + s) = ringToReg r + ringToReg s := rfl

theorem ringToReg_smul (c : F) (r : soergelRing F N) :
    ringToReg (c • r) = c • ringToReg r := rfl

theorem regToRing_lsmul (r : soergelRing F N) (x : regularBimodule F N) :
    regToRing ((regularBimodule F N).lsmul r x) = r * regToRing x := rfl

theorem regToRing_rsmul (x : regularBimodule F N) (r : soergelRing F N) :
    regToRing ((regularBimodule F N).rsmul x r) = regToRing x * r := mul_comm r (regToRing x)

theorem mem_regularBimodule_piece_iff {k : ℤ} {x : regularBimodule F N} :
    x ∈ (regularBimodule F N).piece k ↔ regToRing x ∈ soergelGrading F N k := by
  change regToRing x ∈ (soergelInternalGrading F N).piece k ↔ _
  rw [soergelInternalGrading_piece]

/-- Canonical equivalence `leftSpec (regularBimodule F N) ≃ₗ[F] F`. -/
noncomputable def leftSpecRegularEquiv : leftSpec (regularBimodule F N) ≃ₗ[F] F :=
  let augLin : regularBimodule F N →ₗ[F] F :=
    { toFun := fun r ↦ soergelAug F N (regToRing r)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun c r ↦ map_smul _ c (regToRing r) }
  let unitLin : F →ₗ[F] leftSpec (regularBimodule F N) :=
    { toFun := fun c ↦
        leftSpecMk (regularBimodule F N) (ringToReg (algebraMap F (soergelRing F N) c))
      map_add' := fun c₁ c₂ ↦ by rw [map_add, ringToReg_add, map_add]
      map_smul' := fun c x ↦ by
        rw [smul_eq_mul, map_mul, ← Algebra.smul_def, ringToReg_smul, map_smul]; rfl }
  LinearEquiv.ofLinearMap
    ((leftAugSub (regularBimodule F N)).liftQ augLin fun x hx ↦ by
      rw [LinearMap.mem_ker]
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨r, hr, z, rfl⟩
        have hr0 : soergelAug F N r = 0 := mem_soergelAugIdeal_iff.mp hr
        change soergelAug F N (r * regToRing z) = 0
        rw [map_mul, hr0, zero_mul]
      | zero => exact map_zero _
      | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
      | smul c _ _ ih => rw [map_smul, ih, smul_zero])
    unitLin
    (by
      refine LinearMap.ext fun c ↦ ?_
      change soergelAug F N (algebraMap F (soergelRing F N) c) = c
      exact (soergelAug F N).commutes c)
    (by
      refine LinearMap.ext fun v ↦ ?_
      obtain ⟨r, rfl⟩ := leftSpecMk_surjective (regularBimodule F N) v
      change leftSpecMk (regularBimodule F N)
          (ringToReg (algebraMap F (soergelRing F N) (soergelAug F N (regToRing r)))) =
        leftSpecMk (regularBimodule F N) r
      rw [← sub_eq_zero, ← map_sub, leftSpecMk_eq_zero_iff]
      have h1 : ringToReg (algebraMap F (soergelRing F N) (soergelAug F N (regToRing r))) - r =
          (regularBimodule F N).lsmul
            (-(regToRing r - algebraMap F (soergelRing F N) (soergelAug F N (regToRing r))))
            (ringToReg 1) := by
        change algebraMap F (soergelRing F N) (soergelAug F N (regToRing r)) - regToRing r =
          -(regToRing r - algebraMap F (soergelRing F N) (soergelAug F N (regToRing r))) * 1
        ring
      rw [h1]
      exact mem_leftAugSub_lsmul
        (Submodule.neg_mem _ (sub_algebraMap_soergelAug_mem (regToRing r))) (ringToReg 1))

@[simp]
theorem leftSpecRegularEquiv_mk (r : regularBimodule F N) :
    leftSpecRegularEquiv (leftSpecMk (regularBimodule F N) r) = soergelAug F N (regToRing r) := rfl

theorem leftSpecRegular_piece_eq_bot {k : ℤ} (hk : k ≠ 0) :
    (leftSpecGrading (regularBimodule F N)).piece k = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
  obtain ⟨r, hr, rfl⟩ := mem_leftSpecGrading_piece_iff.mp hv
  rw [leftSpecMk_eq_zero_iff]
  have h1 : r = (regularBimodule F N).lsmul (regToRing r) (ringToReg 1) := by
    change regToRing r = regToRing r * 1; ring
  rw [h1]
  have hr' : regToRing r ∈ soergelGrading F N k := mem_regularBimodule_piece_iff.mp hr
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · rw [soergelGrading_eq_bot_of_neg F N hneg, Submodule.mem_bot] at hr'
    rw [hr', (regularBimodule F N).lsmul_zero]; exact Submodule.zero_mem _
  · exact mem_leftAugSub_lsmul (mem_soergelAugIdeal_of_pos hpos hr') (ringToReg 1)

section FrobRightSpec

variable {ι : Type uι} {M : Type uM} [AddCommGroup M] [Module F M] [CharZero F]
  (P : RootPairing ι F M N)

/-- Pair constructor into `frobTensorRight P B i`. -/
def frobRightMk {B : GradedRBimodule F N} (i : ι) (a b : B) : frobTensorRight P B i := (a, b)

/-- First projection from `frobTensorRight P B i`. -/
def frobRightFst {B : GradedRBimodule F N} {i : ι} (x : frobTensorRight P B i) : B := x.1

/-- Second projection from `frobTensorRight P B i`. -/
def frobRightSnd {B : GradedRBimodule F N} {i : ι} (x : frobTensorRight P B i) : B := x.2

@[simp] theorem frobRightFst_mk {B : GradedRBimodule F N} (i : ι) (a b : B) :
    frobRightFst P (frobRightMk P i a b) = a := rfl

@[simp] theorem frobRightSnd_mk {B : GradedRBimodule F N} (i : ι) (a b : B) :
    frobRightSnd P (frobRightMk P i a b) = b := rfl

theorem demazureOp_ι_mul_halfCoroot (i : ι) (y : N) :
    (demazureOp P i).demazure (SymmetricAlgebra.ι F N y * halfCoroot P i) =
      SymmetricAlgebra.ι F N ((2 : F)⁻¹ • (y + P.coreflection i y)) := by
  have hdecomp := frobenius_decomp P i (SymmetricAlgebra.ι F N y)
  rw [demazureOp_ι P i y, ← Algebra.smul_def] at hdecomp
  have h1 : (demazureOp P i).demazure (SymmetricAlgebra.ι F N y * halfCoroot P i) =
      SymmetricAlgebra.ι F N y - (P.root' i y) • halfCoroot P i := by
    linear_combination -hdecomp
  rw [h1, halfCoroot_eq, ← map_smul, ← map_sub]
  congr 1
  have hhalf : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by
    have h2 : (2 : F) ≠ 0 := two_ne_zero; field_simp [h2]; norm_num
  rw [P.coreflection_apply, smul_add, smul_sub, ← add_sub_assoc, ← add_smul, hhalf, one_smul,
    smul_smul, smul_smul, mul_comm ((2 : F)⁻¹)]

/-- Canonical equivalence `leftSpec (frobTensorRight P B i) ≃ₗ[F] leftSpec B × leftSpec B`. -/
noncomputable def leftSpecFrobRightEquiv (B : GradedRBimodule F N) (i : ι) :
    leftSpec (frobTensorRight P B i) ≃ₗ[F] leftSpec B × leftSpec B :=
  let fwd : frobTensorRight P B i →ₗ[F] leftSpec B × leftSpec B :=
    { toFun := fun x ↦ (leftSpecMk B (frobRightFst P x), leftSpecMk B (frobRightSnd P x))
      map_add' := fun _ _ ↦ Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ ↦ Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
  let inlF : B →ₗ[F] leftSpec (frobTensorRight P B i) :=
    { toFun := fun a ↦ leftSpecMk (frobTensorRight P B i) (frobRightMk P i a 0)
      map_add' := fun a₁ a₂ ↦ by
        have h : frobRightMk P i (a₁ + a₂) 0 = frobRightMk P i a₁ 0 + frobRightMk P i a₂ 0 :=
          Prod.ext rfl (add_zero (0 : B)).symm
        rw [h, map_add]
      map_smul' := fun c a ↦ by
        have h : frobRightMk P i (c • a) 0 = c • frobRightMk P i a 0 :=
          Prod.ext rfl (smul_zero c).symm
        rw [h, map_smul]; rfl }
  let inrF : B →ₗ[F] leftSpec (frobTensorRight P B i) :=
    { toFun := fun b ↦ leftSpecMk (frobTensorRight P B i) (frobRightMk P i 0 b)
      map_add' := fun b₁ b₂ ↦ by
        have h : frobRightMk P i 0 (b₁ + b₂) = frobRightMk P i 0 b₁ + frobRightMk P i 0 b₂ :=
          Prod.ext (add_zero (0 : B)).symm rfl
        rw [h, map_add]
      map_smul' := fun c b ↦ by
        have h : frobRightMk P i 0 (c • b) = c • frobRightMk P i 0 b :=
          Prod.ext (smul_zero c).symm rfl
        rw [h, map_smul]; rfl }
  LinearEquiv.ofLinearMap
    ((leftAugSub (frobTensorRight P B i)).liftQ fwd fun x hx ↦ by
      rw [LinearMap.mem_ker]
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨r, hr, z, rfl⟩
        exact Prod.ext (leftSpecMk_eq_zero_iff.mpr (mem_leftAugSub_lsmul hr (frobRightFst P z)))
          (leftSpecMk_eq_zero_iff.mpr (mem_leftAugSub_lsmul hr (frobRightSnd P z)))
      | zero => exact map_zero _
      | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
      | smul c _ _ ih => rw [map_smul, ih, smul_zero])
    (((leftAugSub B).liftQ inlF fun x hx ↦ by
        rw [LinearMap.mem_ker]
        induction hx using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨r, hr, z, rfl⟩
          have hpair : frobRightMk P i (B.lsmul r z) 0 =
              (frobTensorRight P B i).lsmul r (frobRightMk P i z 0) :=
            Prod.ext rfl (B.lsmul_zero_right r).symm
          change leftSpecMk (frobTensorRight P B i) (frobRightMk P i (B.lsmul r z) 0) = 0
          rw [hpair, leftSpecMk_eq_zero_iff]
          exact mem_leftAugSub_lsmul hr (frobRightMk P i z 0)
        | zero => exact map_zero _
        | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
        | smul c _ _ ih => rw [map_smul, ih, smul_zero]).coprod
      ((leftAugSub B).liftQ inrF fun x hx ↦ by
        rw [LinearMap.mem_ker]
        induction hx using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨r, hr, z, rfl⟩
          have hpair : frobRightMk P i 0 (B.lsmul r z) =
              (frobTensorRight P B i).lsmul r (frobRightMk P i 0 z) :=
            Prod.ext (B.lsmul_zero_right r).symm rfl
          change leftSpecMk (frobTensorRight P B i) (frobRightMk P i 0 (B.lsmul r z)) = 0
          rw [hpair, leftSpecMk_eq_zero_iff]
          exact mem_leftAugSub_lsmul hr (frobRightMk P i 0 z)
        | zero => exact map_zero _
        | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
        | smul c _ _ ih => rw [map_smul, ih, smul_zero]))
    (by
      refine LinearMap.ext fun ⟨p₁, p₂⟩ ↦ ?_
      obtain ⟨a, rfl⟩ := leftSpecMk_surjective B p₁
      obtain ⟨b, rfl⟩ := leftSpecMk_surjective B p₂
      change (leftSpecMk B a, leftSpecMk B (0 : B)) + (leftSpecMk B (0 : B), leftSpecMk B b) =
        (leftSpecMk B a, leftSpecMk B b)
      simp)
    (by
      refine LinearMap.ext fun v ↦ ?_
      obtain ⟨x, rfl⟩ := leftSpecMk_surjective (frobTensorRight P B i) v
      change leftSpecMk (frobTensorRight P B i) (frobRightMk P i (frobRightFst P x) 0) +
          leftSpecMk (frobTensorRight P B i) (frobRightMk P i 0 (frobRightSnd P x)) =
        leftSpecMk (frobTensorRight P B i) x
      rw [← map_add]; congr 1
      exact Prod.ext (add_zero (frobRightFst P x)) (zero_add (frobRightSnd P x)))

@[simp]
theorem leftSpecFrobRightEquiv_mk (B : GradedRBimodule F N) (i : ι)
    (x : frobTensorRight P B i) :
    leftSpecFrobRightEquiv P B i (leftSpecMk (frobTensorRight P B i) x) =
      (leftSpecMk B (frobRightFst P x), leftSpecMk B (frobRightSnd P x)) := rfl

theorem leftSpecFrobRightEquiv_mem_piece_iff (B : GradedRBimodule F N) (i : ι) (m : ℤ)
    (v : leftSpec (frobTensorRight P B i)) :
    v ∈ (leftSpecGrading (frobTensorRight P B i)).piece m ↔
      (leftSpecFrobRightEquiv P B i v).1 ∈ (leftSpecGrading B).piece (m + 1) ∧
      (leftSpecFrobRightEquiv P B i v).2 ∈ (leftSpecGrading B).piece (m - 1) := by
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := mem_leftSpecGrading_piece_iff.mp hv
    have hx' := (frob_piece_iff P B i m x).mp hx
    have hx1 : frobRightFst P x ∈ B.piece (m + 1) := hx'.1
    have hx2 : frobRightSnd P x ∈ B.piece (m - 1) := by
      have h : frobRightSnd P x ∈ B.piece (m + -1) := hx'.2
      simpa [sub_eq_add_neg] using h
    rw [leftSpecFrobRightEquiv_mk]
    exact ⟨leftSpecMk_mem_piece hx1, leftSpecMk_mem_piece hx2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, ha'⟩ := mem_leftSpecGrading_piece_iff.mp h1
    obtain ⟨b, hb, hb'⟩ := mem_leftSpecGrading_piece_iff.mp h2
    have hv : v = leftSpecMk (frobTensorRight P B i) (frobRightMk P i a b) :=
      (leftSpecFrobRightEquiv P B i).injective <| by
        rw [leftSpecFrobRightEquiv_mk, frobRightFst_mk, frobRightSnd_mk]
        exact Prod.ext ha'.symm hb'.symm
    rw [hv]
    refine leftSpecMk_mem_piece ((frob_piece_iff P B i m (frobRightMk P i a b)).mpr ⟨ha, ?_⟩)
    change b ∈ B.piece (m + -1)
    simpa [sub_eq_add_neg] using hb

theorem leftSpecFrobRightEquiv_rsmul (B : GradedRBimodule F N) (i : ι) (r : soergelRing F N)
    (v : leftSpec (frobTensorRight P B i)) :
    leftSpecFrobRightEquiv P B i (leftSpecRsmul (frobTensorRight P B i) r v) =
      (leftSpecRsmul B ((demazureOp P i).demazure (r * halfCoroot P i))
          (leftSpecFrobRightEquiv P B i v).1 +
        leftSpecRsmul B (halfCoroot P i ^ 2 * (demazureOp P i).demazure r)
          (leftSpecFrobRightEquiv P B i v).2,
       leftSpecRsmul B ((demazureOp P i).demazure r)
          (leftSpecFrobRightEquiv P B i v).1 +
        leftSpecRsmul B ((demazureOp P i).demazure (r * halfCoroot P i))
          (leftSpecFrobRightEquiv P B i v).2) := by
  obtain ⟨x, rfl⟩ := leftSpecMk_surjective (frobTensorRight P B i) v
  rw [leftSpecRsmul_mk, leftSpecFrobRightEquiv_mk, leftSpecFrobRightEquiv_mk]
  refine Prod.ext ?_ ?_
  · dsimp only
    change leftSpecMk B
        (B.rsmul (frobRightFst P x) ((demazureOp P i).demazure (r * halfCoroot P i)) +
          B.rsmul (frobRightSnd P x) (halfCoroot P i ^ 2 * (demazureOp P i).demazure r)) = _
    rw [map_add, leftSpecRsmul_mk, leftSpecRsmul_mk]
  · dsimp only
    change leftSpecMk B
        (B.rsmul (frobRightFst P x) ((demazureOp P i).demazure r) +
          B.rsmul (frobRightSnd P x) ((demazureOp P i).demazure (r * halfCoroot P i))) = _
    rw [map_add, leftSpecRsmul_mk, leftSpecRsmul_mk]

theorem leftSpecFrobRightEquiv_rsmul_ι (B : GradedRBimodule F N) (i : ι) (y : N)
    (v : leftSpec (frobTensorRight P B i)) :
    leftSpecFrobRightEquiv P B i
        (leftSpecRsmul (frobTensorRight P B i) (SymmetricAlgebra.ι F N y) v) =
      (leftSpecRsmul B (SymmetricAlgebra.ι F N ((2 : F)⁻¹ • (y + P.coreflection i y)))
          (leftSpecFrobRightEquiv P B i v).1 +
        (P.root' i y) • leftSpecRsmul B (halfCoroot P i ^ 2)
          (leftSpecFrobRightEquiv P B i v).2,
       leftSpecRsmul B (SymmetricAlgebra.ι F N ((2 : F)⁻¹ • (y + P.coreflection i y)))
          (leftSpecFrobRightEquiv P B i v).2 +
        (P.root' i y) • (leftSpecFrobRightEquiv P B i v).1) := by
  rw [leftSpecFrobRightEquiv_rsmul, demazureOp_ι P i y, demazureOp_ι_mul_halfCoroot P i y,
    leftSpecRsmul_mul, leftSpecRsmul_algebraMap]
  refine Prod.ext ?_ ?_ <;> simp [add_comm]

end FrobRightSpec

end LeftSpec

/-! ### Invariant `R`-Valued Bilinear Forms on Graded Bimodules -/

section InvariantForm

variable {F : Type uF} {N : Type uN} [Field F] [AddCommGroup N] [Module F N]

/-- A graded symmetric `(R, R)`-invariant `R`-valued bilinear form on a graded `(R, R)`-bimodule:
`R`-bilinear in the *left* action and self-adjoint for the *right* action. -/
structure InvariantForm (B : GradedRBimodule F N) where
  /-- Underlying `R`-valued pairing `B → B → R`. -/
  toFun : B → B → soergelRing F N
  /-- Left additivity. -/
  add_left : ∀ x₁ x₂ y, toFun (x₁ + x₂) y = toFun x₁ y + toFun x₂ y
  /-- Left `R`-linearity in the first variable. -/
  lsmul_left : ∀ r x y, toFun (B.lsmul r x) y = r * toFun x y
  /-- Symmetry. -/
  symm : ∀ x y, toFun x y = toFun y x
  /-- Self-adjointness of right multiplication by `R`. -/
  rsmul_adj : ∀ r x y, toFun (B.rsmul x r) y = toFun x (B.rsmul y r)
  /-- Homogeneity of degree `0`. -/
  deg_mem : ∀ {p q : ℤ} {x y : B}, x ∈ B.piece p → y ∈ B.piece q →
    toFun x y ∈ soergelGrading F N (p + q)

namespace InvariantForm

variable {B C : GradedRBimodule F N}

theorem add_right (ω : InvariantForm B) (x y₁ y₂ : B) :
    ω.toFun x (y₁ + y₂) = ω.toFun x y₁ + ω.toFun x y₂ := by
  rw [ω.symm, ω.add_left, ω.symm y₁, ω.symm y₂]

theorem lsmul_right (ω : InvariantForm B) (r : soergelRing F N) (x y : B) :
    ω.toFun x (B.lsmul r y) = r * ω.toFun x y := by
  rw [ω.symm, ω.lsmul_left, ω.symm y x]

theorem smul_left (ω : InvariantForm B) (c : F) (x y : B) :
    ω.toFun (c • x) y = c • ω.toFun x y := by
  rw [← B.lsmul_algebraMap' c x, ω.lsmul_left, Algebra.smul_def]

theorem smul_right (ω : InvariantForm B) (c : F) (x y : B) :
    ω.toFun x (c • y) = c • ω.toFun x y := by
  rw [ω.symm, ω.smul_left, ω.symm y x]

theorem zero_left (ω : InvariantForm B) (y : B) : ω.toFun 0 y = 0 := by
  rw [← zero_smul F (0 : B), ω.smul_left, zero_smul]

theorem zero_right (ω : InvariantForm B) (x : B) : ω.toFun x 0 = 0 := by
  rw [ω.symm, ω.zero_left]

theorem neg_left (ω : InvariantForm B) (x y : B) : ω.toFun (-x) y = -ω.toFun x y := by
  rw [← neg_one_smul F x, ω.smul_left, neg_one_smul]

theorem neg_right (ω : InvariantForm B) (x y : B) : ω.toFun x (-y) = -ω.toFun x y := by
  rw [ω.symm, ω.neg_left, ω.symm]

theorem aug_eq_zero_of_mem_leftAugSub_right (ω : InvariantForm B) (x : B) {y : B}
    (hy : y ∈ leftAugSub B) : soergelAug F N (ω.toFun x y) = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨r, hr, w, rfl⟩
    have hr0 : soergelAug F N r = 0 := mem_soergelAugIdeal_iff.mp hr
    rw [ω.lsmul_right, map_mul, hr0, zero_mul]
  | zero => rw [ω.zero_right, map_zero]
  | add _ _ _ _ ih₁ ih₂ => rw [ω.add_right, map_add, ih₁, ih₂, add_zero]
  | smul c _ _ ih => rw [ω.smul_right, map_smul, ih, smul_zero]

theorem aug_eq_zero_of_mem_leftAugSub_left (ω : InvariantForm B) {x : B}
    (hx : x ∈ leftAugSub B) (y : B) : soergelAug F N (ω.toFun x y) = 0 := by
  rw [ω.symm]; exact ω.aug_eq_zero_of_mem_leftAugSub_right y hx

/-- Partial specialization `leftSpec B →ₗ[F] F` of `ω` with fixed first argument `x : B`. -/
noncomputable def specBilinRight (ω : InvariantForm B) (x : B) : leftSpec B →ₗ[F] F :=
  (leftAugSub B).liftQ
    { toFun := fun y ↦ soergelAug F N (ω.toFun x y)
      map_add' := fun y₁ y₂ ↦ by rw [ω.add_right, map_add]
      map_smul' := fun c y ↦ by rw [ω.smul_right, map_smul]; rfl }
    fun _ hy ↦ ω.aug_eq_zero_of_mem_leftAugSub_right x hy

/-- Descent of `ω : InvariantForm B` to an `F`-bilinear form on `leftSpec B`. -/
noncomputable def specBilin (ω : InvariantForm B) : BilinForm F (leftSpec B) :=
  (leftAugSub B).liftQ
    { toFun := fun x ↦ ω.specBilinRight x
      map_add' := fun x₁ x₂ ↦ by
        refine LinearMap.ext fun v ↦ ?_; obtain ⟨y, rfl⟩ := leftSpecMk_surjective B v
        change soergelAug F N (ω.toFun (x₁ + x₂) y) =
          soergelAug F N (ω.toFun x₁ y) + soergelAug F N (ω.toFun x₂ y)
        rw [ω.add_left, map_add]
      map_smul' := fun c x ↦ by
        refine LinearMap.ext fun v ↦ ?_; obtain ⟨y, rfl⟩ := leftSpecMk_surjective B v
        change soergelAug F N (ω.toFun (c • x) y) = c • soergelAug F N (ω.toFun x y)
        rw [ω.smul_left, map_smul] }
    fun x hx ↦ by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun v ↦ ?_; obtain ⟨y, rfl⟩ := leftSpecMk_surjective B v
      exact ω.aug_eq_zero_of_mem_leftAugSub_left hx y

@[simp]
theorem specBilin_mk (ω : InvariantForm B) (x y : B) :
    ω.specBilin (leftSpecMk B x) (leftSpecMk B y) = soergelAug F N (ω.toFun x y) := rfl

theorem specBilin_symm (ω : InvariantForm B) (u v : leftSpec B) :
    ω.specBilin u v = ω.specBilin v u := by
  obtain ⟨x, rfl⟩ := leftSpecMk_surjective B u
  obtain ⟨y, rfl⟩ := leftSpecMk_surjective B v
  simp only [specBilin_mk, ω.symm]

theorem specBilin_deg_zero (ω : InvariantForm B) {p q : ℤ} {u v : leftSpec B}
    (hu : u ∈ (leftSpecGrading B).piece p) (hv : v ∈ (leftSpecGrading B).piece q)
    (hpq : p + q ≠ 0) : ω.specBilin u v = 0 := by
  obtain ⟨x, hx, rfl⟩ := mem_leftSpecGrading_piece_iff.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_leftSpecGrading_piece_iff.mp hv
  rw [specBilin_mk]
  have hmem := ω.deg_mem hx hy
  rcases lt_or_gt_of_ne hpq with hneg | hpos
  · rw [soergelGrading_eq_bot_of_neg F N hneg, Submodule.mem_bot] at hmem
    rw [hmem, map_zero]
  · exact soergelAug_eq_zero_of_pos F N hpos hmem

theorem specBilin_rsmul_adj (ω : InvariantForm B) (r : soergelRing F N) (u v : leftSpec B) :
    ω.specBilin (leftSpecRsmul B r u) v = ω.specBilin u (leftSpecRsmul B r v) := by
  obtain ⟨x, rfl⟩ := leftSpecMk_surjective B u
  obtain ⟨y, rfl⟩ := leftSpecMk_surjective B v
  simp only [leftSpecRsmul_mk, specBilin_mk, ω.rsmul_adj]

/-- Pullback of an invariant form along a degree-`0` bimodule morphism `f : C ⟶ B`. -/
def pullback (f : C ⟶ B) (ω : InvariantForm B) : InvariantForm C where
  toFun x y := ω.toFun (f x) (f y)
  add_left x₁ x₂ y := by rw [f.map_add, ω.add_left]
  lsmul_left r x y := by rw [f.map_lsmul, ω.lsmul_left]
  symm x y := ω.symm (f x) (f y)
  rsmul_adj r x y := by rw [f.map_rsmul, f.map_rsmul, ω.rsmul_adj]
  deg_mem hx hy := ω.deg_mem (f.map_piece hx) (f.map_piece hy)

@[simp]
theorem pullback_apply (f : C ⟶ B) (ω : InvariantForm B) (x y : C) :
    (ω.pullback f).toFun x y = ω.toFun (f x) (f y) := rfl

@[simp]
theorem specBilin_pullback (f : C ⟶ B) (ω : InvariantForm B) (u v : leftSpec C) :
    (ω.pullback f).specBilin u v = ω.specBilin (leftSpecMap f u) (leftSpecMap f v) := by
  obtain ⟨x, rfl⟩ := leftSpecMk_surjective C u
  obtain ⟨y, rfl⟩ := leftSpecMk_surjective C v
  rfl

/-- Scalar multiple of an invariant form by `c : F`. -/
def scale (c : F) (ω : InvariantForm B) : InvariantForm B where
  toFun x y := c • ω.toFun x y
  add_left x₁ x₂ y := by rw [ω.add_left, smul_add]
  lsmul_left r x y := by rw [ω.lsmul_left, mul_smul_comm]
  symm x y := by rw [ω.symm]
  rsmul_adj r x y := by rw [ω.rsmul_adj]
  deg_mem hx hy := Submodule.smul_mem _ c (ω.deg_mem hx hy)

@[simp]
theorem scale_apply (c : F) (ω : InvariantForm B) (x y : B) :
    (ω.scale c).toFun x y = c • ω.toFun x y := rfl

@[simp]
theorem specBilin_scale (c : F) (ω : InvariantForm B) (u v : leftSpec B) :
    (ω.scale c).specBilin u v = c * ω.specBilin u v := by
  obtain ⟨x, rfl⟩ := leftSpecMk_surjective B u
  obtain ⟨y, rfl⟩ := leftSpecMk_surjective B v
  simp [specBilin_mk]

/-- Orthogonal direct sum of invariant forms on `prodBimodule B C`. -/
def prod (ω₁ : InvariantForm B) (ω₂ : InvariantForm C) : InvariantForm (prodBimodule B C) where
  toFun x y := ω₁.toFun x.1 y.1 + ω₂.toFun x.2 y.2
  add_left x₁ x₂ y := by
    change ω₁.toFun (x₁.1 + x₂.1) y.1 + ω₂.toFun (x₁.2 + x₂.2) y.2 = _
    rw [ω₁.add_left, ω₂.add_left]; ring
  lsmul_left r x y := by
    change ω₁.toFun (B.lsmul r x.1) y.1 + ω₂.toFun (C.lsmul r x.2) y.2 = _
    rw [ω₁.lsmul_left, ω₂.lsmul_left, mul_add]
  symm x y := by rw [ω₁.symm, ω₂.symm]
  rsmul_adj r x y := by
    change ω₁.toFun (B.rsmul x.1 r) y.1 + ω₂.toFun (C.rsmul x.2 r) y.2 =
      ω₁.toFun x.1 (B.rsmul y.1 r) + ω₂.toFun x.2 (C.rsmul y.2 r)
    rw [ω₁.rsmul_adj, ω₂.rsmul_adj]
  deg_mem {p q x y} hx hy := by
    change x ∈ (B.grading.prod C.grading).piece p at hx
    change y ∈ (B.grading.prod C.grading).piece q at hy
    rw [TauCeti.InternalGrading.prod_piece] at hx hy
    exact Submodule.add_mem _ (ω₁.deg_mem hx.1 hy.1) (ω₂.deg_mem hx.2 hy.2)

section
variable (F N)

/-- Canonical invariant form `(r, s) ↦ r * s` on `regularBimodule F N`. -/
def regularForm : InvariantForm (regularBimodule F N) where
  toFun r s := regToRing r * regToRing s
  add_left r₁ r₂ s := add_mul (regToRing r₁) (regToRing r₂) (regToRing s)
  lsmul_left r x y := mul_assoc r (regToRing x) (regToRing y)
  symm r s := mul_comm (regToRing r) (regToRing s)
  rsmul_adj r x y := by rw [regToRing_rsmul, regToRing_rsmul]; ring
  deg_mem hx hy := SetLike.GradedMul.mul_mem (A := soergelGrading F N)
    (mem_regularBimodule_piece_iff.mp hx) (mem_regularBimodule_piece_iff.mp hy)

end

@[simp]
theorem regularForm_apply (r s : regularBimodule F N) :
    (regularForm F N).toFun r s = regToRing r * regToRing s := rfl

theorem regularForm_specBilin_eq (u v : leftSpec (regularBimodule F N)) :
    (regularForm F N).specBilin u v =
      leftSpecRegularEquiv u * leftSpecRegularEquiv v := by
  obtain ⟨r, rfl⟩ := leftSpecMk_surjective (regularBimodule F N) u
  obtain ⟨s, rfl⟩ := leftSpecMk_surjective (regularBimodule F N) v
  simp [specBilin_mk]

theorem regularForm_specBilin_nondegenerate : (regularForm F N).specBilin.Nondegenerate := by
  refine ⟨fun u hu ↦ leftSpecRegularEquiv.injective ?_,
    fun u hu ↦ leftSpecRegularEquiv.injective ?_⟩
  · have h1 := hu (leftSpecMk (regularBimodule F N) (ringToReg 1))
    rw [regularForm_specBilin_eq, leftSpecRegularEquiv_mk] at h1
    change leftSpecRegularEquiv u * soergelAug F N 1 = 0 at h1
    simpa using h1
  · have h1 := hu (leftSpecMk (regularBimodule F N) (ringToReg 1))
    rw [regularForm_specBilin_eq, leftSpecRegularEquiv_mk] at h1
    change soergelAug F N 1 * leftSpecRegularEquiv u = 0 at h1
    simpa using h1

section FrobRightForm

variable {ι : Type uι} {M : Type uM} [AddCommGroup M] [Module F M] [CharZero F]
  (P : RootPairing ι F M N)

/-- Canonical Frobenius invariant form `((x₁, x₂), (y₁, y₂)) ↦ ω x₁ y₂ + ω x₂ y₁` on
`frobTensorRight P B i`. -/
def frobTensorRightForm (ω : InvariantForm B) (i : ι) :
    InvariantForm (frobTensorRight P B i) where
  toFun x y := ω.toFun (frobRightFst P x) (frobRightSnd P y) +
    ω.toFun (frobRightSnd P x) (frobRightFst P y)
  add_left x₁ x₂ y := by
    change ω.toFun (frobRightFst P x₁ + frobRightFst P x₂) (frobRightSnd P y) +
      ω.toFun (frobRightSnd P x₁ + frobRightSnd P x₂) (frobRightFst P y) = _
    rw [ω.add_left, ω.add_left]; ring
  lsmul_left r x y := by
    change ω.toFun (B.lsmul r (frobRightFst P x)) (frobRightSnd P y) +
      ω.toFun (B.lsmul r (frobRightSnd P x)) (frobRightFst P y) = _
    rw [ω.lsmul_left, ω.lsmul_left, mul_add]
  symm x y := by
    rw [ω.symm (frobRightFst P x) (frobRightSnd P y),
      ω.symm (frobRightSnd P x) (frobRightFst P y), add_comm]
  rsmul_adj r x y := by
    set x₁ := frobRightFst P x; set x₂ := frobRightSnd P x
    set y₁ := frobRightFst P y; set y₂ := frobRightSnd P y
    change ω.toFun (B.rsmul x₁ ((demazureOp P i).demazure (r * halfCoroot P i)) +
          B.rsmul x₂ (halfCoroot P i ^ 2 * (demazureOp P i).demazure r)) y₂ +
        ω.toFun (B.rsmul x₁ ((demazureOp P i).demazure r) +
          B.rsmul x₂ ((demazureOp P i).demazure (r * halfCoroot P i))) y₁ =
      ω.toFun x₁ (B.rsmul y₁ ((demazureOp P i).demazure r) +
          B.rsmul y₂ ((demazureOp P i).demazure (r * halfCoroot P i))) +
        ω.toFun x₂ (B.rsmul y₁ ((demazureOp P i).demazure (r * halfCoroot P i)) +
          B.rsmul y₂ (halfCoroot P i ^ 2 * (demazureOp P i).demazure r))
    rw [ω.add_left, ω.add_left, ω.add_right, ω.add_right, ω.rsmul_adj, ω.rsmul_adj,
      ω.rsmul_adj, ω.rsmul_adj]
    ring
  deg_mem {p q x y} hx hy := by
    have hx' := (frob_piece_iff P B i p x).mp hx
    have hy' := (frob_piece_iff P B i q y).mp hy
    refine Submodule.add_mem _ ?_ ?_
    · have h1 := ω.deg_mem hx'.1 hy'.2
      rwa [show p + 1 + (q + -1) = p + q by omega] at h1
    · have h2 := ω.deg_mem hx'.2 hy'.1
      rwa [show p + -1 + (q + 1) = p + q by omega] at h2

@[simp]
theorem frobTensorRightForm_apply (ω : InvariantForm B) (i : ι) (x y : frobTensorRight P B i) :
    (frobTensorRightForm P ω i).toFun x y =
      ω.toFun (frobRightFst P x) (frobRightSnd P y) +
      ω.toFun (frobRightSnd P x) (frobRightFst P y) := rfl

theorem frobTensorRightForm_specBilin_eq (ω : InvariantForm B) (i : ι)
    (u v : leftSpec (frobTensorRight P B i)) :
    (frobTensorRightForm P ω i).specBilin u v =
      ω.specBilin (leftSpecFrobRightEquiv P B i u).1 (leftSpecFrobRightEquiv P B i v).2 +
      ω.specBilin (leftSpecFrobRightEquiv P B i u).2 (leftSpecFrobRightEquiv P B i v).1 := by
  obtain ⟨x, rfl⟩ := leftSpecMk_surjective (frobTensorRight P B i) u
  obtain ⟨y, rfl⟩ := leftSpecMk_surjective (frobTensorRight P B i) v
  simp [specBilin_mk, map_add]

theorem frobTensorRightForm_specBilin_nondegenerate {ω : InvariantForm B}
    (hnd : ω.specBilin.Nondegenerate) (i : ι) :
    (frobTensorRightForm P ω i).specBilin.Nondegenerate := by
  let e := leftSpecFrobRightEquiv P B i
  refine ⟨fun u hu ↦ e.injective ?_, fun u hu ↦ e.injective ?_⟩
  · rw [map_zero]
    refine Prod.ext (hnd.1 (e u).1 fun w ↦ ?_) (hnd.1 (e u).2 fun w ↦ ?_)
    · have h := hu (e.symm (0, w))
      rw [frobTensorRightForm_specBilin_eq, LinearEquiv.apply_symm_apply] at h
      simpa using h
    · have h := hu (e.symm (w, 0))
      rw [frobTensorRightForm_specBilin_eq, LinearEquiv.apply_symm_apply] at h
      simpa using h
  · rw [map_zero]
    refine Prod.ext (hnd.2 (e u).1 fun w ↦ ?_) (hnd.2 (e u).2 fun w ↦ ?_)
    · have h := hu (e.symm (0, w))
      rw [frobTensorRightForm_specBilin_eq, LinearEquiv.apply_symm_apply] at h
      simpa using h
    · have h := hu (e.symm (w, 0))
      rw [frobTensorRightForm_specBilin_eq, LinearEquiv.apply_symm_apply] at h
      simpa using h

/-- Canonical invariant form on `tensorBimodule B (wallBimodule P i)` pulled back along
`tensorWallRightIso P B i`. -/
noncomputable def tensorWallRightForm (ω : InvariantForm B) (i : ι) :
    InvariantForm (tensorBimodule B (wallBimodule P i)) :=
  (frobTensorRightForm P ω i).pullback (tensorWallRightIso P B i).hom

/-- Canonical left-`R`-bilinear invariant form on the Bott–Samelson bimodule
`bottSamelson P b l`. -/
noncomputable def bottSamelsonForm (b : P.Base) :
    (l : List b.support) → InvariantForm (bottSamelson P b l)
  | [] => regularForm F N
  | i :: l => tensorWallRightForm P (bottSamelsonForm b l) i.1

theorem bottSamelsonForm_specBilin_nondegenerate (b : P.Base) (l : List b.support) :
    (bottSamelsonForm P b l).specBilin.Nondegenerate := by
  induction l with
  | nil => exact regularForm_specBilin_nondegenerate
  | cons i l ih =>
    have hndF := frobTensorRightForm_specBilin_nondegenerate P ih i.1
    let e := leftSpecEquiv (tensorWallRightIso P (bottSamelson P b l) i.1)
    change (tensorWallRightForm P (bottSamelsonForm P b l) i.1).specBilin.Nondegenerate
    refine ⟨fun u hu ↦ e.injective (hndF.1 (e u) fun w ↦ ?_),
      fun u hu ↦ e.injective (hndF.2 (e u) fun w ↦ ?_)⟩
    · obtain ⟨v, rfl⟩ := e.surjective w
      have h := hu v
      simpa [tensorWallRightForm, e, leftSpecEquiv] using h
    · obtain ⟨v, rfl⟩ := e.surjective w
      have h := hu v
      simpa [tensorWallRightForm, e, leftSpecEquiv] using h

end FrobRightForm

end InvariantForm

end InvariantForm

end SoergelBimodule
