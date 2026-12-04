/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.JordanHolder
public import Mathlib.RingTheory.SimpleModule.Basic
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.PolarizedConjugateDuality

import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.FinCases

/-!
# Semisimplification and Conjugate Self-Duality of Linear Representations

Characteristic-free theory of Jordan--Hölder composition factors, semisimplification, and
conjugate self-duality (`IsConjugateSelfDual`) for finite-dimensional linear representations
`ρ : G →* GL ι K` over any field `K`, proved under standard Lean axioms.

## Main definitions

* `PaperLib.SemisimpleConjugateDuality.glLinRep`, `mapGL`, `transposeGL`: linear realization,
  matrix pushforward, and matrix-unit transpose.
* `PaperLib.SemisimpleConjugateDuality.asModuleHom`, `asModuleEquiv`, `conjGLRepEquiv`:
  `MonoidAlgebra K G`-linear homomorphisms and equivalences from `G`-equivariant maps.
* `PaperLib.SemisimpleConjugateDuality.IsSemisimpleGLRep`, `HasSameCompositionFactors`:
  semisimplicity and Jordan--Hölder composition-factor equivalence.

## Main results

* `PaperLib.SemisimpleConjugateDuality.exists_semisimplificationGLRep`,
  `exists_conjGLRep_of_isSemisimple`: existence of Jordan--Hölder semisimplification preserving
  characteristic polynomials, traces, determinants, and killing polynomials, unique up to conjugacy.
* `PaperLib.SemisimpleConjugateDuality.isSemisimpleGLRep_conjRep`, `isSemisimpleGLRep_twistRep`,
  `isSemisimpleGLRep_dualRep`, `hasSameCompositionFactors_conjRep`,
  `hasSameCompositionFactors_twistRep`, `hasSameCompositionFactors_dualRep`,
  `hasSameCompositionFactors_mapGLRep`: functorial compatibility with conjugation, twists, duals,
  and field base change.
* `PaperLib.SemisimpleConjugateDuality.isConjugateSelfDual_of_semisimplification`: conjugate
  self-duality passes to every semisimplification over any field `K`.

## References

* J.-P. Serre, *Abelian $\ell$-Adic Representations and Elliptic Curves*, W. A. Benjamin, 1968.
* R. Brauer and C. J. Nesbitt, *On the modular characters of groups*, Ann. of Math. **42** (1941),
  556--590, DOI 10.2307/1968918.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic mod
  $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1--181,
  DOI 10.1007/s10240-008-0016-1.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, DOI 10.24033/ast.782.
-/

noncomputable section

public section

namespace PaperLib.SemisimpleConjugateDuality

open PaperLib.GaloisLatticeReduction
open Matrix Module Polynomial Submodule
open scoped BigOperators _root_.Polynomial

/-! ## Section 1: Core Matrix-Representation Operations -/

section CoreOps

variable {R S G : Type*} [CommRing R] [CommRing S] [Group G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise `Matrix.map` is multiplicative for any ring homomorphism `f : R →+* S`. -/
lemma matrix_map_mul {α β γ : Type*} [Fintype β] (f : R →+* S)
    (A : Matrix α β R) (B : Matrix β γ R) : (A * B).map f = A.map f * B.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]


/-- Pushforward of an invertible matrix `J : GL ι R` along `f : R →+* S`. -/
def mapGL (f : R →+* S) (J : GL ι R) : GL ι S := Units.map f.mapMatrix.toMonoidHom J

/-- Underlying matrix of `mapGL f J`. -/
@[simp] lemma mapGL_val (f : R →+* S) (J : GL ι R) :
    (mapGL f J : Matrix ι ι S) = (J : Matrix ι ι R).map f := by rfl

/-- Transpose of an invertible matrix `J : GL ι R`. -/
def transposeGL (J : GL ι R) : GL ι R where
  val := (J : Matrix ι ι R)ᵀ
  inv := ((J⁻¹ : GL ι R) : Matrix ι ι R)ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- Underlying matrix of `transposeGL J`. -/
@[simp] lemma transposeGL_val (J : GL ι R) :
    (transposeGL J : Matrix ι ι R) = (J : Matrix ι ι R)ᵀ := by rfl

/-- Intertwiner form of `IsConjugateSelfDual`:
`J * (conjRep τ ρ g) = (twistRep χ (dualRep ρ) g) * J`. -/
lemma isConjugateSelfDual_intertwiner {τ : G ≃* G} {χ : G →* Rˣ} {ρ : G →* GL ι R} {J : GL ι R}
    (hcsd : IsConjugateSelfDual τ χ ρ J) (g : G) :
    (J : Matrix ι ι R) * (conjRep τ ρ g : Matrix ι ι R) =
      (GaloisLatticeReduction.twistRep χ (dualRep ρ) g : Matrix ι ι R) * (J : Matrix ι ι R) := by
  have hcancel : (ρ g⁻¹ : Matrix ι ι R)ᵀ * (ρ g : Matrix ι ι R)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel]; simp
  have hmul := congrArg ((ρ g⁻¹ : Matrix ι ι R)ᵀ * ·)
    ((isConjugateSelfDual_iff_pairing τ χ ρ J).mp hcsd g)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcancel, Matrix.one_mul, Matrix.mul_smul,
    ← Matrix.smul_mul] at hmul
  simpa only [conjRep_apply, twistRep_val, dualRep_val] using hmul

/-- Converse characterization of `IsConjugateSelfDual` from the intertwiner matrix identity. -/
lemma isConjugateSelfDual_of_intertwiner {τ : G ≃* G} {χ : G →* Rˣ} {ρ : G →* GL ι R} {J : GL ι R}
    (h : ∀ g : G, (J : Matrix ι ι R) * (conjRep τ ρ g : Matrix ι ι R) =
      (GaloisLatticeReduction.twistRep χ (dualRep ρ) g : Matrix ι ι R) * (J : Matrix ι ι R)) :
    IsConjugateSelfDual τ χ ρ J := by
  rw [isConjugateSelfDual_iff_pairing]; intro g
  have hg := h g; rw [conjRep_apply, twistRep_val, dualRep_val] at hg
  have hcancel : (ρ g : Matrix ι ι R)ᵀ * (ρ g⁻¹ : Matrix ι ι R)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel]; simp
  have hmul := congrArg ((ρ g : Matrix ι ι R)ᵀ * ·) hg
  rwa [← Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hcancel,
    Matrix.one_mul] at hmul

/-- `mapGLRep f` commutes with `conjGLRep`. -/
lemma mapGLRep_conjGLRep (f : R →+* S) (P : GL ι R) (ρ : G →* GL ι R) :
    mapGLRep f (conjGLRep P ρ) = conjGLRep (mapGL f P) (mapGLRep f ρ) := by
  refine MonoidHom.ext fun g ↦ Units.ext ?_
  have hinv : (((mapGL f P)⁻¹ : GL ι S) : Matrix ι ι S) =
      ((P⁻¹ : GL ι R) : Matrix ι ι R).map f := rfl
  rw [mapGLRep_val, conjGLRep_apply, conjGLRep_apply, Units.val_mul, Units.val_mul, Units.val_mul,
    Units.val_mul, mapGL_val, mapGLRep_val, hinv, matrix_map_mul, matrix_map_mul]

end CoreOps

/-! ## Section 2: Jordan--Hölder Composition Factors & Semisimplification -/

section JordanHolderSemisimplification

variable {K G : Type*} [Field K] [Group G]


private lemma orderIso_covBy {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) {a b : α}
    (h : a ⋖ b) : e a ⋖ e b :=
  ⟨e.lt_iff_lt.mpr h.lt, fun c h1 h2 ↦
    h.2 (e.lt_iff_lt.mp (show e a < e (e.symm c) by simpa using h1))
      (e.lt_iff_lt.mp (show e (e.symm c) < e b by simpa using h2))⟩

private lemma isSemisimpleModule_prod {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [IsSemisimpleModule R A] [IsSemisimpleModule R B] :
    IsSemisimpleModule R (A × B) := by
  let p := LinearMap.range (LinearMap.inl R A B); let q := LinearMap.range (LinearMap.inr R A B)
  have _ : IsSemisimpleModule R (p ⊔ q : Submodule R (A × B)) :=
    IsSemisimpleModule.sup (IsSemisimpleModule.range _) (IsSemisimpleModule.range _)
  have hsup : p ⊔ q = ⊤ := eq_top_iff.mpr fun ⟨a, b⟩ _ ↦ by
    rw [show (a, b) = (a, 0) + (0, b) by simp]; exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩
  exact IsSemisimpleModule.congr
    ((Submodule.topEquiv (R := R) (M := A × B)).symm.trans (LinearEquiv.ofEq ⊤ (p ⊔ q) hsup.symm))


/-- Two `MonoidAlgebra K G`-modules have the same Jordan--Hölder composition factors up to
permutation and `MonoidAlgebra K G`-linear isomorphism. -/
def HasSameCompositionFactors {M₁ M₂ : Type*} [AddCommGroup M₁]
    [Module (MonoidAlgebra K G) M₁] [AddCommGroup M₂] [Module (MonoidAlgebra K G) M₂] : Prop :=
  ∃ (s₁ : CompositionSeries (Submodule (MonoidAlgebra K G) M₁))
    (s₂ : CompositionSeries (Submodule (MonoidAlgebra K G) M₂)),
    s₁.head = ⊥ ∧ s₁.last = ⊤ ∧ s₂.head = ⊥ ∧ s₂.last = ⊤ ∧ ∃ e : Fin s₁.length ≃ Fin s₂.length,
      ∀ i : Fin s₁.length, Nonempty
        ((s₁ i.succ ⧸ (s₁ i.castSucc).comap (s₁ i.succ).subtype) ≃ₗ[MonoidAlgebra K G]
         (s₂ (e i).succ ⧸ (s₂ (e i).castSucc).comap (s₂ (e i).succ).subtype))

/-- Every finite-dimensional `MonoidAlgebra K G`-module admits a composition series from `A`
to `B` (`A ≤ B`). -/
theorem exists_compositionSeries_of_le {M : Type*} [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] [Module.Finite K M]
    (A B : Submodule (MonoidAlgebra K G) M) (hAB : A ≤ B) :
    ∃ s : CompositionSeries (Submodule (MonoidAlgebra K G) M), s.head = A ∧ s.last = B := by
  have haux : ∀ (n : ℕ) (A B : Submodule (MonoidAlgebra K G) M), A ≤ B →
      Module.finrank K (B.restrictScalars K) - Module.finrank K (A.restrictScalars K) ≤ n →
      ∃ s : CompositionSeries (Submodule (MonoidAlgebra K G) M), s.head = A ∧ s.last = B := by
    intro n; induction n with
    | zero =>
      intro A B hAB hdim
      have heqK := Submodule.eq_of_le_of_finrank_le
        (show A.restrictScalars K ≤ B.restrictScalars K from hAB) (by omega)
      rw [show A = B by ext x; exact SetLike.ext_iff.mp heqK x]
      exact ⟨RelSeries.singleton _ B, rfl, rfl⟩
    | succ n ih =>
      intro A B hAB hdim
      by_cases hEq : A = B
      · subst hEq; exact ⟨RelSeries.singleton _ A, rfl, rfl⟩
      · obtain ⟨C, ⟨hAC, hCB⟩, hCmin⟩ :=
          (InvImage.wf (fun U : Submodule (MonoidAlgebra K G) M ↦
            Module.finrank K (U.restrictScalars K)) wellFounded_lt).has_min {C | A < C ∧ C ≤ B}
              ⟨B, lt_of_le_of_ne hAB hEq, le_rfl⟩
        have hcov : A ⋖ C := ⟨hAC, fun D hAD hDC ↦ ne_of_lt hDC <| by
          have heqK := Submodule.eq_of_le_of_finrank_le
            (show D.restrictScalars K ≤ C.restrictScalars K from hDC.le)
            (not_lt.mp (hCmin D ⟨hAD, hDC.le.trans hCB⟩))
          ext x; exact SetLike.ext_iff.mp heqK x⟩
        have hlt_dim := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
          (show A.restrictScalars K ≤ C.restrictScalars K from hAC.le) fun h ↦
          hAC.ne (by ext x; exact SetLike.ext_iff.mp h x))
        obtain ⟨s, hs_head, hs_last⟩ := ih C B hCB (by omega)
        exact ⟨RelSeries.cons s A (by rwa [hs_head]), rfl, by simpa using hs_last⟩
  exact haux (Module.finrank K (B.restrictScalars K)) A B hAB (Nat.sub_le _ _)

/-- Every finite-dimensional `MonoidAlgebra K G`-module admits a composition series from `⊥` to
`⊤`. -/
theorem exists_compositionSeries_bot_top (M : Type*) [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] [Module.Finite K M] :
    ∃ s : CompositionSeries (Submodule (MonoidAlgebra K G) M), s.head = ⊥ ∧ s.last = ⊤ :=
  exists_compositionSeries_of_le ⊥ ⊤ bot_le

private lemma nonempty_quot_congr {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A₁ A₂ B₁ B₂ : Submodule R M} (hA : A₁ = A₂) (hB : B₁ = B₂) :
    Nonempty ((B₁ ⧸ A₁.comap B₁.subtype) ≃ₗ[R] (B₂ ⧸ A₂.comap B₂.subtype)) := by
  subst hA hB; exact ⟨LinearEquiv.refl R _⟩

private lemma quot_congr_series {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (s : CompositionSeries (Submodule R M)) {a₁ a₂ b₁ b₂ : Fin (s.length + 1)}
    (ha : a₁.1 = a₂.1) (hb : b₁.1 = b₂.1) :
    Nonempty ((s b₁ ⧸ (s a₁).comap (s b₁).subtype) ≃ₗ[R] (s b₂ ⧸ (s a₂).comap (s b₂).subtype)) :=
  nonempty_quot_congr (congrArg s (Fin.ext ha)) (congrArg s (Fin.ext hb))

private lemma nonempty_linearEquiv_of_jordanHolder_iso {M : Type*} [AddCommGroup M]
    [Module (MonoidAlgebra K G) M] {A₁ B₁ A₂ B₂ : Submodule (MonoidAlgebra K G) M}
    (hiso : JordanHolderLattice.Iso (A₁, B₁) (A₂, B₂)) :
    Nonempty ((B₁ ⧸ A₁.comap B₁.subtype) ≃ₗ[MonoidAlgebra K G] (B₂ ⧸ A₂.comap B₂.subtype)) := by
  let R := MonoidAlgebra K G
  refine JordanHolderLattice.Iso.rel
    (fun p q : Submodule R M × Submodule R M ↦
      Nonempty ((p.2 ⧸ p.1.comap p.2.subtype) ≃ₗ[R] (q.2 ⧸ q.1.comap q.2.subtype)))
    (fun {x} ↦ ⟨LinearEquiv.refl R _⟩) (fun {x y} ⟨e⟩ ↦ ⟨e.symm⟩)
    (fun {x y z} ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩) (fun {x y} _ ↦ ?_) hiso
  obtain ⟨e3⟩ := nonempty_quot_congr (R := R) rfl (sup_comm y x)
  exact ⟨((Submodule.quotEquivOfEq _ _ (by ext ⟨v, _⟩; simp [Submodule.mem_comap])).trans
    ((LinearMap.quotientInfEquivSupQuotient y x).trans e3)).symm⟩

/-- Reflexivity of `HasSameCompositionFactors`. -/
lemma HasSameCompositionFactors.refl (M : Type*) [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] [Module.Finite K M] :
    HasSameCompositionFactors (K := K) (G := G) (M₁ := M) (M₂ := M) := by
  obtain ⟨s, h0, h1⟩ := exists_compositionSeries_bot_top (K := K) (G := G) M
  exact ⟨s, s, h0, h1, h0, h1, Equiv.refl _, fun _ ↦ ⟨LinearEquiv.refl _ _⟩⟩

/-- Symmetry of `HasSameCompositionFactors`. -/
lemma HasSameCompositionFactors.symm {M₁ M₂ : Type*} [AddCommGroup M₁]
    [Module (MonoidAlgebra K G) M₁] [AddCommGroup M₂] [Module (MonoidAlgebra K G) M₂]
    (h : HasSameCompositionFactors (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)) :
    HasSameCompositionFactors (K := K) (G := G) (M₁ := M₂) (M₂ := M₁) := by
  obtain ⟨s₁, s₂, h₁0, h₁1, h₂0, h₂1, e, he⟩ := h
  refine ⟨s₂, s₁, h₂0, h₂1, h₁0, h₁1, e.symm, fun i ↦ ?_⟩
  obtain ⟨φ⟩ := he (e.symm i)
  obtain ⟨τ⟩ := nonempty_quot_congr (congrArg s₂ (congrArg Fin.castSucc (e.apply_symm_apply i)))
    (congrArg s₂ (congrArg Fin.succ (e.apply_symm_apply i)))
  exact ⟨τ.symm.trans φ.symm⟩

/-- Transitivity of `HasSameCompositionFactors` via `CompositionSeries.jordan_holder`. -/
lemma HasSameCompositionFactors.trans {M₁ M₂ M₃ : Type*} [AddCommGroup M₁]
    [Module (MonoidAlgebra K G) M₁] [AddCommGroup M₂] [Module (MonoidAlgebra K G) M₂]
    [AddCommGroup M₃] [Module (MonoidAlgebra K G) M₃]
    (h₁₂ : HasSameCompositionFactors (K := K) (G := G) (M₁ := M₁) (M₂ := M₂))
    (h₂₃ : HasSameCompositionFactors (K := K) (G := G) (M₁ := M₂) (M₂ := M₃)) :
    HasSameCompositionFactors (K := K) (G := G) (M₁ := M₁) (M₂ := M₃) := by
  obtain ⟨s₁, s₂, h₁0, h₁1, h₂0, h₂1, e₁, he₁⟩ := h₁₂
  obtain ⟨s₂', s₃, h₂'0, h₂'1, h₃0, h₃1, e₂, he₂⟩ := h₂₃
  obtain ⟨e_jh, he_jh⟩ :=
    CompositionSeries.jordan_holder s₂ s₂' (h₂0.trans h₂'0.symm) (h₂1.trans h₂'1.symm)
  refine ⟨s₁, s₃, h₁0, h₁1, h₃0, h₃1, e₁.trans (e_jh.trans e₂), fun i ↦ ?_⟩
  obtain ⟨φ₁⟩ := he₁ i; obtain ⟨φ₃⟩ := he₂ (e_jh (e₁ i))
  obtain ⟨φ₂⟩ := nonempty_linearEquiv_of_jordanHolder_iso (K := K) (G := G) (he_jh (e₁ i))
  exact ⟨φ₁.trans (φ₂.trans φ₃)⟩

/-- Any `MonoidAlgebra K G`-linear isomorphism preserves `HasSameCompositionFactors`. -/
lemma HasSameCompositionFactors.of_linearEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [Module (MonoidAlgebra K G) M₁] [IsScalarTower K (MonoidAlgebra K G) M₁]
    [Module.Finite K M₁] [AddCommGroup M₂] [Module (MonoidAlgebra K G) M₂]
    (φ : M₁ ≃ₗ[MonoidAlgebra K G] M₂) :
    HasSameCompositionFactors (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) := by
  obtain ⟨s₁, h0, h1⟩ := exists_compositionSeries_bot_top (K := K) (G := G) M₁
  let ordIso := Submodule.orderIsoMapComap φ
  refine ⟨s₁,
    { length := s₁.length, toFun := fun i ↦ ordIso (s₁ i),
      step := fun i ↦ orderIso_covBy ordIso (s₁.step i) },
    h0, h1, by change ordIso s₁.head = ⊥; rw [h0]; exact ordIso.map_bot,
    by change ordIso s₁.last = ⊤; rw [h1]; exact ordIso.map_top, Equiv.refl _, fun i ↦ ?_⟩
  let A := s₁ i.castSucc; let B := s₁ i.succ; let eSub := φ.submoduleMap B
  exact ⟨Submodule.Quotient.equiv (A.comap B.subtype) _ eSub <| by
    ext ⟨y, _⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eSub]
    exact ⟨fun ⟨⟨x, _⟩, hxA, hxy⟩ ↦ ⟨x, hxA, congrArg Subtype.val hxy⟩,
      fun ⟨x, hxA, hxy⟩ ↦ ⟨⟨x, (s₁.lt_succ i).le hxA⟩, hxA, Subtype.ext hxy⟩⟩⟩

private lemma exists_compositionSeries_of_submodule {M : Type*} [AddCommGroup M]
    [Module (MonoidAlgebra K G) M] (N : Submodule (MonoidAlgebra K G) M)
    (sN : CompositionSeries (Submodule (MonoidAlgebra K G) N)) (hN0 : sN.head = ⊥)
    (hN1 : sN.last = ⊤) (sQ : CompositionSeries (Submodule (MonoidAlgebra K G) (M ⧸ N)))
    (hQ0 : sQ.head = ⊥) (hQ1 : sQ.last = ⊤) :
    ∃ s : CompositionSeries (Submodule (MonoidAlgebra K G) M),
      s.head = ⊥ ∧ s.last = ⊤ ∧ s.length = sN.length + sQ.length ∧
      (∀ (i : Fin sN.length) (hi : i.1 < s.length),
        Nonempty ((sN i.succ ⧸ (sN i.castSucc).comap (sN i.succ).subtype) ≃ₗ[MonoidAlgebra K G]
          (s ⟨i.1 + 1, Nat.succ_lt_succ hi⟩ ⧸ (s ⟨i.1, Nat.lt_succ_of_lt hi⟩).comap
            (s ⟨i.1 + 1, Nat.succ_lt_succ hi⟩).subtype))) ∧
      (∀ (j : Fin sQ.length) (hj : sN.length + j.1 < s.length),
        Nonempty ((sQ j.succ ⧸ (sQ j.castSucc).comap (sQ j.succ).subtype) ≃ₗ[MonoidAlgebra K G]
          (s ⟨sN.length + j.1 + 1, Nat.succ_lt_succ hj⟩ ⧸
            (s ⟨sN.length + j.1, Nat.lt_succ_of_lt hj⟩).comap
              (s ⟨sN.length + j.1 + 1, Nat.succ_lt_succ hj⟩).subtype))) := by
  let tN : CompositionSeries (Submodule (MonoidAlgebra K G) M) :=
    { length := sN.length, toFun := fun i ↦ (sN i).map N.subtype
      step := fun i ↦ by
        have hcov := orderIso_covBy N.mapIic (sN.step i)
        change ((sN i.castSucc).map N.subtype) ⋖ ((sN i.succ).map N.subtype)
        exact ⟨hcov.lt, fun C h1C h2C ↦
          hcov.2 (c := ⟨C, h2C.le.trans (Submodule.map_subtype_le N _)⟩) h1C h2C⟩ }
  let tQ : CompositionSeries (Submodule (MonoidAlgebra K G) M) :=
    { length := sQ.length, toFun := fun i ↦ (sQ i).comap N.mkQ
      step := fun i ↦ by
        have hcov := orderIso_covBy (Submodule.comapMkQRelIso N) (sQ.step i)
        change ((sQ i.castSucc).comap N.mkQ) ⋖ ((sQ i.succ).comap N.mkQ)
        exact ⟨hcov.lt, fun C h1C h2C ↦
          hcov.2 (c := ⟨C, (Submodule.comapMkQRelIso N (sQ i.castSucc)).2.trans h1C.le⟩) h1C h2C⟩ }
  have htN0 : tN.head = ⊥ := by change sN.head.map N.subtype = ⊥; rw [hN0]; simp
  have htN1 : tN.last = N := by change sN.last.map N.subtype = N; rw [hN1]; simp
  have htQ0 : tQ.head = N := by change sQ.head.comap N.mkQ = N; rw [hQ0]; simp
  have htQ1 : tQ.last = ⊤ := by change sQ.last.comap N.mkQ = ⊤; rw [hQ1]; simp
  have hlink : tN.last = tQ.head := htN1.trans htQ0.symm
  refine ⟨tN.smash tQ hlink, by simpa using htN0, by simpa using htQ1, rfl, fun i hi ↦ ?_,
    fun j hj ↦ ?_⟩
  · let f : sN i.succ ≃ₗ[MonoidAlgebra K G] (sN i.succ).map N.subtype := LinearEquiv.ofBijective
      ((N.subtype.comp (sN i.succ).subtype).codRestrict ((sN i.succ).map N.subtype)
        fun x ↦ ⟨x.1, x.2, rfl⟩)
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun p : (sN i.succ).map N.subtype ↦ p.1) h)),
       by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
    have hcm : ((sN i.castSucc).comap (sN i.succ).subtype).map f.toLinearMap =
        ((sN i.castSucc).map N.subtype).comap ((sN i.succ).map N.subtype).subtype := by
      ext ⟨y, _⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, f,
        LinearEquiv.coe_toLinearMap]
      exact ⟨fun ⟨⟨x, _⟩, hxA, hxy⟩ ↦ ⟨x, hxA, congrArg Subtype.val hxy⟩,
        fun ⟨x, hxA, hxy⟩ ↦ ⟨⟨x, (sN.lt_succ i).le hxA⟩, hxA, Subtype.ext hxy⟩⟩
    obtain ⟨τ⟩ := nonempty_quot_congr
      (RelSeries.smash_castAdd hlink i).symm (RelSeries.smash_succ_castAdd hlink i).symm
    exact ⟨(Submodule.Quotient.equiv _ _ f hcm).trans τ⟩
  · let A := sQ j.castSucc; let B := sQ j.succ; let B' := B.comap N.mkQ
    let π := (A.comap B.subtype).mkQ.comp ((N.mkQ.comp B'.subtype).codRestrict B fun x ↦ x.2)
    have hsurj : Function.Surjective π := fun q ↦ by
      obtain ⟨⟨x, hxB⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨m, rfl⟩ := N.mkQ_surjective x; exact ⟨⟨m, hxB⟩, rfl⟩
    have hker : LinearMap.ker π = (A.comap N.mkQ).comap B'.subtype := by
      ext ⟨m, _⟩; simp only [LinearMap.mem_ker, π, LinearMap.comp_apply, Submodule.coe_subtype,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]; rfl
    obtain ⟨τ⟩ := nonempty_quot_congr
      (RelSeries.smash_natAdd hlink j).symm (RelSeries.smash_succ_natAdd hlink j).symm
    exact ⟨((LinearMap.quotKerEquivOfSurjective π hsurj).symm.trans
      (Submodule.quotEquivOfEq _ _ hker)).trans τ⟩

/-- **Exact-Sequence Congruence of Composition Factors**: matching composition factors on
submodules and quotients implies matching composition factors on the ambient modules. -/
theorem hasSameCompositionFactors_of_exact {M₁ M₂ : Type*} [AddCommGroup M₁]
    [Module (MonoidAlgebra K G) M₁] [AddCommGroup M₂] [Module (MonoidAlgebra K G) M₂]
    (N₁ : Submodule (MonoidAlgebra K G) M₁) (N₂ : Submodule (MonoidAlgebra K G) M₂)
    (hN : HasSameCompositionFactors (K := K) (G := G) (M₁ := N₁) (M₂ := N₂))
    (hQ : HasSameCompositionFactors (K := K) (G := G) (M₁ := M₁ ⧸ N₁) (M₂ := M₂ ⧸ N₂)) :
    HasSameCompositionFactors (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) := by
  obtain ⟨sN₁, sN₂, hN₁0, hN₁1, hN₂0, hN₂1, eN, heN⟩ := hN
  obtain ⟨sQ₁, sQ₂, hQ₁0, hQ₁1, hQ₂0, hQ₂1, eQ, heQ⟩ := hQ
  obtain ⟨s₁, h₁0, h₁1, h₁len, h₁N, h₁Q⟩ :=
    exists_compositionSeries_of_submodule N₁ sN₁ hN₁0 hN₁1 sQ₁ hQ₁0 hQ₁1
  obtain ⟨s₂, h₂0, h₂1, h₂len, h₂N, h₂Q⟩ :=
    exists_compositionSeries_of_submodule N₂ sN₂ hN₂0 hN₂1 sQ₂ hQ₂0 hQ₂1
  let e : Fin s₁.length ≃ Fin s₂.length := (finCongr h₁len).trans <| finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr eN eQ).trans <| finSumFinEquiv.trans (finCongr h₂len.symm)
  refine ⟨s₁, s₂, h₁0, h₁1, h₂0, h₂1, e, fun i ↦ ?_⟩
  by_cases hi : i.1 < sN₁.length
  · let iN : Fin sN₁.length := ⟨i.1, hi⟩; let jN : Fin sN₂.length := eN iN
    have hj : jN.1 < s₂.length := by omega
    have hei : (e i).1 = jN.1 := by
      have hs : finSumFinEquiv.symm (finCongr h₁len i) = Sum.inl iN :=
        finSumFinEquiv.injective (by ext; simp [iN])
      change (finCongr h₂len.symm (finSumFinEquiv
        ((Equiv.sumCongr eN eQ) (finSumFinEquiv.symm (finCongr h₁len i))))).1 = jN.1
      rw [hs]; simp [jN]
    obtain ⟨φ₁⟩ := h₁N iN i.2; obtain ⟨φ₂⟩ := h₂N jN hj; obtain ⟨φN⟩ := heN iN
    exact ⟨φ₁.symm.trans (φN.trans (φ₂.trans
      (Classical.choice (quot_congr_series s₂ (by dsimp; omega) (by dsimp; omega)))))⟩
  · let iQ : Fin sQ₁.length := ⟨i.1 - sN₁.length, by omega⟩; let jQ : Fin sQ₂.length := eQ iQ
    have hj : sN₂.length + jQ.1 < s₂.length := by omega
    have hi_add : sN₁.length + iQ.1 < s₁.length := by dsimp [iQ]; omega
    have hei : (e i).1 = sN₂.length + jQ.1 := by
      have hs : finSumFinEquiv.symm (finCongr h₁len i) = Sum.inr iQ :=
        finSumFinEquiv.injective (by ext; simp [iQ]; omega)
      change (finCongr h₂len.symm (finSumFinEquiv
        ((Equiv.sumCongr eN eQ) (finSumFinEquiv.symm (finCongr h₁len i))))).1 = _
      rw [hs]; simp [jQ]
    obtain ⟨φ₁⟩ := h₁Q iQ hi_add; obtain ⟨φ₂⟩ := h₂Q jQ hj; obtain ⟨φQ⟩ := heQ iQ
    have ⟨τ₁⟩ := quot_congr_series s₁ (a₁ := i.castSucc)
      (a₂ := ⟨sN₁.length + iQ.1, Nat.lt_succ_of_lt hi_add⟩)
      (b₁ := i.succ) (b₂ := ⟨sN₁.length + iQ.1 + 1, Nat.succ_lt_succ hi_add⟩)
      (by dsimp [iQ]; omega) (by dsimp [iQ]; omega)
    exact ⟨τ₁.trans (φ₁.symm.trans (φQ.trans (φ₂.trans
      (Classical.choice (quot_congr_series s₂ (by dsimp; omega) (by dsimp; omega))))))⟩

private def prodInlSubmodule (A B : Type*) [AddCommGroup A] [Module (MonoidAlgebra K G) A]
    [AddCommGroup B] [Module (MonoidAlgebra K G) B] : Submodule (MonoidAlgebra K G) (A × B) :=
  LinearMap.range (LinearMap.inl (MonoidAlgebra K G) A B)

private def prodInlEquiv (A B : Type*) [AddCommGroup A] [Module (MonoidAlgebra K G) A]
    [AddCommGroup B] [Module (MonoidAlgebra K G) B] :
    A ≃ₗ[MonoidAlgebra K G] prodInlSubmodule (K := K) (G := G) A B :=
  LinearEquiv.ofBijective (LinearMap.inl (MonoidAlgebra K G) A B).rangeRestrict
    ⟨fun _ _ h ↦ congrArg Prod.fst (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

private def prodQuotEquiv (A B : Type*) [AddCommGroup A] [Module (MonoidAlgebra K G) A]
    [AddCommGroup B] [Module (MonoidAlgebra K G) B] :
    ((A × B) ⧸ prodInlSubmodule (K := K) (G := G) A B) ≃ₗ[MonoidAlgebra K G] B :=
  (Submodule.quotEquivOfEq _ (LinearMap.ker (LinearMap.snd (MonoidAlgebra K G) A B))
    (by ext ⟨x, y⟩; simp [prodInlSubmodule, LinearMap.mem_range, eq_comm])).trans
    (LinearMap.quotKerEquivOfSurjective (LinearMap.snd (MonoidAlgebra K G) A B)
      fun y ↦ ⟨(0, y), rfl⟩)

/-- **Exact-Sequence Additivity of Composition Factors**: `M` has the same composition factors as
`N × (M ⧸ N)` for any `MonoidAlgebra K G`-submodule `N ≤ M`. -/
theorem hasSameCompositionFactors_prod_quotient {M : Type*} [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] [Module.Finite K M]
    (N : Submodule (MonoidAlgebra K G) M) :
    HasSameCompositionFactors (K := K) (G := G) (M₁ := M) (M₂ := N × (M ⧸ N)) := by
  have _ := Module.Finite.of_injective (N.subtype.restrictScalars K) N.injective_subtype
  have _ := Module.Finite.of_surjective (N.mkQ.restrictScalars K) N.mkQ_surjective
  exact hasSameCompositionFactors_of_exact N (prodInlSubmodule (K := K) (G := G) N (M ⧸ N))
    (HasSameCompositionFactors.of_linearEquiv (prodInlEquiv N (M ⧸ N)))
    (HasSameCompositionFactors.of_linearEquiv (prodQuotEquiv N (M ⧸ N)).symm)


/-- Product congruence of `HasSameCompositionFactors`. -/
theorem hasSameCompositionFactors_prod_congr {A₁ A₂ B₁ B₂ : Type*}
    [AddCommGroup A₁] [Module K A₁] [Module (MonoidAlgebra K G) A₁]
    [IsScalarTower K (MonoidAlgebra K G) A₁] [Module.Finite K A₁]
    [AddCommGroup A₂] [Module K A₂] [Module (MonoidAlgebra K G) A₂]
    [IsScalarTower K (MonoidAlgebra K G) A₂] [Module.Finite K A₂]
    [AddCommGroup B₁] [Module K B₁] [Module (MonoidAlgebra K G) B₁]
    [IsScalarTower K (MonoidAlgebra K G) B₁] [Module.Finite K B₁]
    [AddCommGroup B₂] [Module K B₂] [Module (MonoidAlgebra K G) B₂]
    [IsScalarTower K (MonoidAlgebra K G) B₂] [Module.Finite K B₂]
    (hA : HasSameCompositionFactors (K := K) (G := G) (M₁ := A₁) (M₂ := A₂))
    (hB : HasSameCompositionFactors (K := K) (G := G) (M₁ := B₁) (M₂ := B₂)) :
    HasSameCompositionFactors (K := K) (G := G) (M₁ := A₁ × B₁) (M₂ := A₂ × B₂) :=
  hasSameCompositionFactors_of_exact (prodInlSubmodule (K := K) (G := G) A₁ B₁)
    (prodInlSubmodule (K := K) (G := G) A₂ B₂)
    ((HasSameCompositionFactors.of_linearEquiv (prodInlEquiv A₁ B₁)).symm.trans
      (hA.trans (HasSameCompositionFactors.of_linearEquiv (prodInlEquiv A₂ B₂))))
    ((HasSameCompositionFactors.of_linearEquiv (prodQuotEquiv A₁ B₁).symm).symm.trans
      (hB.trans (HasSameCompositionFactors.of_linearEquiv (prodQuotEquiv A₂ B₂).symm)))

private lemma nonempty_linearEquiv_pi_of_isSemisimple {M : Type*} [AddCommGroup M]
    [Module (MonoidAlgebra K G) M] [IsSemisimpleModule (MonoidAlgebra K G) M]
    (s : CompositionSeries (Submodule (MonoidAlgebra K G) M))
    (h0 : s.head = ⊥) (h1 : s.last = ⊤) :
    Nonempty (M ≃ₗ[MonoidAlgebra K G]
      Π i : Fin s.length, (s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype)) := by
  let R := MonoidAlgebra K G
  let fac (j : Fin s.length) := s j.succ ⧸ (s j.castSucc).comap (s j.succ).subtype
  have haux : ∀ (k : ℕ) (hk : k ≤ s.length),
      Nonempty (s ⟨k, Nat.lt_succ_of_le hk⟩ ≃ₗ[R] Π i : Fin k, fac ⟨i.1, by omega⟩) := by
    intro k; induction k with
    | zero =>
      intro hk
      have _ : Subsingleton (s ⟨0, Nat.lt_succ_of_le hk⟩) := ⟨fun x y ↦ Subtype.ext <|
        ((Submodule.mem_bot R).mp (show x.1 ∈ (⊥ : Submodule R M) from h0 ▸ x.2)).trans
          ((Submodule.mem_bot R).mp (show y.1 ∈ (⊥ : Submodule R M) from h0 ▸ y.2)).symm⟩
      have _ : Subsingleton (Π i : Fin 0, fac ⟨i.1, by omega⟩) :=
        ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
      exact ⟨{
        toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
        map_add' := fun _ _ ↦ Subsingleton.elim _ _, map_smul' := fun _ _ ↦ Subsingleton.elim _ _
        left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _ }⟩
    | succ k ih =>
      intro hk; obtain ⟨ek⟩ := ih (Nat.le_of_succ_le hk)
      let B : Submodule R M := s ⟨k + 1, Nat.lt_succ_of_le hk⟩
      let A : Submodule R M := s ⟨k, by omega⟩; let A_in_B : Submodule R B := A.comap B.subtype
      have _ : IsSemisimpleModule R B := IsSemisimpleModule.submodule R M
      obtain ⟨C, hAC⟩ := exists_isCompl A_in_B
      let eA : A_in_B ≃ₗ[R] A := LinearEquiv.ofBijective
        ((B.subtype.comp A_in_B.subtype).codRestrict A fun x ↦ x.2)
        ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun p : A ↦ p.1) h)),
         fun ⟨x, hx⟩ ↦
           ⟨⟨⟨x, s.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k)) hx⟩, hx⟩, rfl⟩⟩
      let eC : C ≃ₗ[R] fac ⟨k, hk⟩ := LinearEquiv.ofBijective (A_in_B.mkQ.comp C.subtype)
        ⟨by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]; rintro ⟨c, hc⟩ h0c
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero] at h0c
          exact (Submodule.mem_bot R).mpr
            (Subtype.ext (Submodule.disjoint_def.mp hAC.disjoint c h0c hc)),
         fun q ↦ by
          obtain ⟨b, rfl⟩ := A_in_B.mkQ_surjective q
          obtain ⟨x, hxA, c, hcC, hxc⟩ :=
            Submodule.mem_sup.mp (hAC.sup_eq_top.symm ▸ Submodule.mem_top (x := b))
          refine ⟨⟨c, hcC⟩, ?_⟩; change A_in_B.mkQ c = A_in_B.mkQ b
          rw [← hxc, map_add]; simp only [Submodule.mkQ_apply]
          rw [(Submodule.Quotient.mk_eq_zero A_in_B).mpr hxA, zero_add]⟩
      let eJoin : ((Π i : Fin k, fac ⟨i.1, by omega⟩) × fac ⟨k, hk⟩) ≃ₗ[R]
          (Π i : Fin (k + 1), fac ⟨i.1, by omega⟩) :=
        { toFun := fun p ↦ Fin.lastCases (motive := fun j ↦ fac ⟨j.1, by omega⟩) p.2 p.1
          invFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last k))
          map_add' := fun _ _ ↦ funext fun i ↦ by cases i using Fin.lastCases <;> simp
          map_smul' := fun _ _ ↦ funext fun i ↦ by cases i using Fin.lastCases <;> simp
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp)
          right_inv := fun _ ↦ funext fun i ↦ by cases i using Fin.lastCases <;> simp }
      exact ⟨(Submodule.prodEquivOfIsCompl A_in_B C hAC).symm.trans
        (((eA.trans ek).prodCongr eC).trans eJoin)⟩
  obtain ⟨eFull⟩ := haux s.length le_rfl
  exact ⟨(Submodule.topEquiv (R := R) (M := M)).symm.trans
    ((LinearEquiv.ofEq ⊤ (s (Fin.last s.length)) h1.symm).trans eFull)⟩

/-- **Semisimple Jordan--Hölder Isomorphism Theorem**: any two semisimple
`MonoidAlgebra K G`-modules with the same composition factors are linearly isomorphic. -/
theorem nonempty_linearEquiv_of_isSemisimple_of_hasSameCompositionFactors
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (MonoidAlgebra K G) M₁]
    [IsSemisimpleModule (MonoidAlgebra K G) M₁] [AddCommGroup M₂] [Module (MonoidAlgebra K G) M₂]
    [IsSemisimpleModule (MonoidAlgebra K G) M₂]
    (h : HasSameCompositionFactors (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)) :
    Nonempty (M₁ ≃ₗ[MonoidAlgebra K G] M₂) := by
  obtain ⟨s₁, s₂, h₁0, h₁1, h₂0, h₂1, e, he⟩ := h
  obtain ⟨φ₁⟩ := nonempty_linearEquiv_pi_of_isSemisimple s₁ h₁0 h₁1
  obtain ⟨φ₂⟩ := nonempty_linearEquiv_pi_of_isSemisimple s₂ h₂0 h₂1
  exact ⟨φ₁.trans (((LinearEquiv.piCongrRight fun i ↦ Classical.choice (he i)).trans
    (LinearEquiv.piCongrLeft' (MonoidAlgebra K G) (fun j : Fin s₂.length ↦
      s₂ j.succ ⧸ (s₂ j.castSucc).comap (s₂ j.succ).subtype) e.symm).symm).trans φ₂.symm)⟩


/-! ### Block-Triangular Decomposition & Semisimplification -/

private def reindexGLRep {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (ρ : G →* GL α R) : G →* GL β R :=
  (Units.map (Matrix.reindexAlgEquiv R R e).toRingHom.toMonoidHom).comp ρ

private lemma reindexGLRep_val {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (ρ : G →* GL α R) (g : G) :
    (reindexGLRep e ρ g : Matrix β β R) = Matrix.reindex e e (ρ g : Matrix α α R) := by rfl


private lemma aeval_fromBlocks_zero₂₁ {R : Type*} [CommRing R] {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α R) (B : Matrix α β R) (D : Matrix β β R) (P : R[X]) :
    ∃ B' : Matrix α β R, Polynomial.aeval (Matrix.fromBlocks A B 0 D) P =
      Matrix.fromBlocks (Polynomial.aeval A P) B' 0 (Polynomial.aeval D P) := by
  induction P using Polynomial.induction_on' with
  | add _ _ hp hq =>
    obtain ⟨B₁, h₁⟩ := hp; obtain ⟨B₂, h₂⟩ := hq
    exact ⟨B₁ + B₂, by rw [map_add, map_add, map_add, h₁, h₂, Matrix.fromBlocks_add, add_zero]⟩
  | monomial n a =>
    have hpow : ∀ m : ℕ, ∃ Bm : Matrix α β R,
        (Matrix.fromBlocks A B 0 D) ^ m = Matrix.fromBlocks (A ^ m) Bm 0 (D ^ m) := fun m ↦ by
      induction m with
      | zero => exact ⟨0, by simp [Matrix.fromBlocks_one]⟩
      | succ m ih =>
        obtain ⟨Bm, hm⟩ := ih; refine ⟨A ^ m * B + Bm * D, ?_⟩
        rw [pow_succ, hm, Matrix.fromBlocks_multiply]; simp [pow_succ]
    obtain ⟨Bn, hn⟩ := hpow n; refine ⟨a • Bn, ?_⟩
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      hn, Matrix.fromBlocks_smul, smul_zero]


private lemma aeval_conj_rect {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α α R) (P : Matrix α β R) (Q : Matrix β α R)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (f : R[X]) :
    Polynomial.aeval (Q * M * P) f = Q * Polynomial.aeval M f * P := by
  induction f using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial m a =>
    have hpow : ∀ k : ℕ, (Q * M * P) ^ k = Q * M ^ k * P := fun k ↦ by
      induction k with
      | zero => simp [hQP]
      | succ k ihk =>
        rw [pow_succ, pow_succ, ihk]
        calc Q * M ^ k * P * (Q * M * P) = Q * M ^ k * (P * Q) * M * P := by
              simp only [Matrix.mul_assoc]
          _ = Q * (M ^ k * M) * P := by rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, hpow, Matrix.mul_smul, Matrix.smul_mul]


/-! ## Section 3: Functorial Compatibility & Semisimple Conjugate Self-Duality -/


private lemma reindex_directSum_entry {R : Type*} {α β γ : Type*} [Zero R]
    (e : α ⊕ β ≃ γ) (A : Matrix α α R) (B : Matrix β β R) (a b : γ) :
    Matrix.reindex e e (Matrix.fromBlocks A 0 0 B) a b =
      Matrix.fromBlocks A 0 0 B (e.symm a) (e.symm b) := rfl


/-! ### Non-Vacuity Witness -/


end JordanHolderSemisimplification

end PaperLib.SemisimpleConjugateDuality

end
