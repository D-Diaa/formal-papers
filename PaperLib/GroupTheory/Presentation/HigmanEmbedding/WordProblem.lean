/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.TorsionFree

import PaperLib.GroupTheory.GraphOfGroups.TorsionFree
import PaperLib.GroupTheory.Presentation.Basic
import TauCeti.Computability.RE
import TauCeti.GroupTheory.FreeGroup.Centralizer
import TauCeti.GroupTheory.FreeGroup.ConjugateBasis
import TauCeti.GroupTheory.HNNExtension
import TauCeti.GroupTheory.PresentedGroup

/-!
# Torsion-Free Finitely Presented Group with Unsolvable Word Problem

Constructs a **torsion-free** finitely presented group with an unsolvable word problem
(`HigmanEmbedding.exists_torsionFree_fp_unsolvable_wordProblem`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), combining:

1. `Nat.Partrec.diagonalHaltingSet` (`K`), which is computably enumerable (`REPred (· ∈ K)`) and
   $\Sigma^0_1$ one-one complete (hence undecidable);
2. the torsion-free recursively presented HNN extension
   `H_K = HNNExtension (FreeGroup (Fin 2)) A_K A_K (MulEquiv.refl A_K)` where
   `A_K = Subgroup.closure {b^e * a * b^(-e) | e ∈ K}` (with `a = FreeGroup.of 0`,
   `b = FreeGroup.of 1`), in which `[t, b^e * a * b^(-e)] = 1` iff `e ∈ K`;
3. the Torsion-Free Higman Embedding Theorem
   (`HigmanEmbedding.exists_torsionFree_fp_embedding_of_rePred_relators`), embedding `H_K` into a
   **torsion-free finitely presented** group `G_K` whose word problem remains undecidable because
   `e ↦ ι(mk R_K ([t₃, b₃^e * a₃ * b₃⁻ᵉ])) = 1` reduces `K` to the word problem of `G_K`.

## Main definitions

* `HigmanEmbedding.haltingConj`: free-group conjugates `b^e * a * b^(-e)` in `FreeGroup (Fin 2)`.
* `HigmanEmbedding.haltingSubgroup`, `HigmanEmbedding.haltingHNN`: the conjugate subgroup
  `⟨haltingConj e | e ∈ K⟩` and the associated HNN extension fixing it pointwise via `t`.
* `HigmanEmbedding.haltingRelator`, `HigmanEmbedding.haltingRelators`: the 3-generator commutator
  relators `[t, b^e * a * b^(-e)]` encoding the diagonal halting set `K`.
* `HigmanEmbedding.toHaltingHNN`, `HigmanEmbedding.haltingPresentedEquivHNN`: canonical surjection
  and isomorphism `PresentedGroup haltingRelators ≃* haltingHNN`.

## Main results

* `HigmanEmbedding.haltingConj_freeLift_injective`, `HigmanEmbedding.haltingConj_mem_closure_iff`:
  freeness and membership characterization for `{haltingConj e}`.
* `HigmanEmbedding.isMulTorsionFree_haltingHNN`, `HigmanEmbedding.rePred_haltingRelators`,
  `HigmanEmbedding.isMulTorsionFree_presentedGroup_haltingRelators`,
  `HigmanEmbedding.haltingRelator_eq_one_iff`: torsion-freeness, recursive enumerability, and
  word-problem encoding of `K` in `PresentedGroup haltingRelators`.
* `HigmanEmbedding.exists_torsionFree_fp_unsolvable_wordProblem`: existence of a finite
  presentation `R ⊆ FreeGroup (Fin m)` (`R.Finite`) such that `IsMulTorsionFree (PresentedGroup R)`
  and `¬ PresentedGroup.HasSolvableWordProblem R`.
* `HigmanEmbedding.exists_torsionFree_fp_group_unsolvable_wordProblem`: abstract group version.
* `HigmanEmbedding.exists_fp_solvable_wordProblem_witness`: sharpness witness showing a nontrivial
  torsion-free finitely presented group (`FreeGroup (Fin 2)`) with solvable word problem.

## References

* W. W. Boone, *The word problem*, Annals of Mathematics **70** (1959), 207–265,
  `doi:10.2307/1970103`.
* G. Higman, *Subgroups of finitely presented groups*, Proceedings of the Royal Society of London.
  Series A **262** (1961), 455–475, `doi:10.1098/rspa.1961.0132`.
* J. L. Britton, *The word problem*, Annals of Mathematics **77** (1963), 16–32,
  `doi:10.2307/1970200`.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Classics in Mathematics,
  Springer-Verlag, Berlin, 2001, `doi:10.1007/978-3-642-61896-3`.
* J. J. Rotman, *An Introduction to the Theory of Groups*, 4th ed., Graduate Texts in Mathematics,
  vol. 148, Springer-Verlag, New York, 1995, `doi:10.1007/978-1-4612-4176-8`.

## Tags

word problem, Higman embedding, HNN extension, torsion-free group, finitely presented group
-/

public section

namespace HigmanEmbedding

section HaltingHNN

open Nat.Partrec

/-- Free-group conjugate `b ^ e * a * b ^ (-e)` in `FreeGroup (Fin 2)` encoding `e : ℕ`, where
`a = FreeGroup.of 0` and `b = FreeGroup.of 1`. -/
@[expose] def haltingConj (e : ℕ) : FreeGroup (Fin 2) :=
  FreeGroup.of 1 ^ (e : ℤ) * FreeGroup.of 0 * FreeGroup.of 1 ^ (-(e : ℤ))

/-- Definitional unfolding of `HigmanEmbedding.haltingConj`. -/
lemma haltingConj_def (e : ℕ) :
    haltingConj e = FreeGroup.of 1 ^ (e : ℤ) * FreeGroup.of 0 * FreeGroup.of 1 ^ (-(e : ℤ)) := rfl

private lemma haltingConj_eq_conj_inv (e : ℕ) :
    haltingConj e = FreeGroup.of 1 ^ (e : ℤ) * FreeGroup.of 0 * (FreeGroup.of 1 ^ (e : ℤ))⁻¹ := by
  simp [haltingConj_def, zpow_neg]

private lemma haltingConj_free_lift_eq :
    (FreeGroup.lift haltingConj : FreeGroup ℕ →* FreeGroup (Fin 2)) =
      FreeGroup.lift fun e : ℕ ↦
        FreeGroup.of (1 : Fin 2) ^ (e : ℤ) * FreeGroup.of 0 * (FreeGroup.of 1 ^ (e : ℤ))⁻¹ := by
  ext e; simp [haltingConj_eq_conj_inv]

/-- `haltingConj` freely generates a free subgroup of `FreeGroup (Fin 2)`: `FreeGroup.lift
haltingConj` is injective. -/
theorem haltingConj_freeLift_injective :
    Function.Injective (FreeGroup.lift haltingConj : FreeGroup ℕ →* FreeGroup (Fin 2)) := by
  rw [haltingConj_free_lift_eq]
  exact FreeGroup.injective_lift_conj_zpow_of_ne zero_ne_one Nat.cast_injective

private lemma mem_of_freeGroup_of_mem_closure {α : Type*} {S : Set α} {e : α}
    (he : FreeGroup.of e ∈ Subgroup.closure (FreeGroup.of '' S)) : e ∈ S := by
  classical
  by_contra hne
  let ψ : FreeGroup α →* Multiplicative ℤ :=
    FreeGroup.lift fun a ↦ if a = e then Multiplicative.ofAdd 1 else 1
  have hle : Subgroup.closure (FreeGroup.of '' S) ≤ ψ.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨a, ha, rfl⟩
    simp [ψ, show a ≠ e from fun h ↦ hne (h ▸ ha)]
  have h1 : ψ (FreeGroup.of e) = 1 := hle he
  simp [ψ] at h1

/-- Membership criterion: `haltingConj e ∈ Subgroup.closure (haltingConj '' S)` if and only if
`e ∈ S`. -/
@[simp, grind =]
theorem haltingConj_mem_closure_iff (S : Set ℕ) (e : ℕ) :
    haltingConj e ∈ Subgroup.closure (haltingConj '' S) ↔ e ∈ S := by
  let φ : FreeGroup ℕ →* FreeGroup (Fin 2) := FreeGroup.lift haltingConj
  have hcl : Subgroup.closure (haltingConj '' S) =
      (Subgroup.closure (FreeGroup.of '' S)).map φ := by
    rw [MonoidHom.map_closure, ← Set.image_comp]
    congr 1; exact Set.image_congr fun k _ ↦ by simp [φ]
  rw [hcl, show haltingConj e = φ (FreeGroup.of e) by simp [φ]]
  constructor
  · rintro ⟨w, hw, hwe⟩
    have hwe' : w = FreeGroup.of e := haltingConj_freeLift_injective hwe
    exact mem_of_freeGroup_of_mem_closure (hwe' ▸ hw)
  · intro he
    exact ⟨FreeGroup.of e, Subgroup.subset_closure ⟨e, he, rfl⟩, rfl⟩

/-- The conjugate subgroup `⟨haltingConj e | e ∈ diagonalHaltingSet⟩` in `FreeGroup (Fin 2)`. -/
@[expose] def haltingSubgroup : Subgroup (FreeGroup (Fin 2)) :=
  Subgroup.closure (haltingConj '' diagonalHaltingSet)

/-- HNN extension of `FreeGroup (Fin 2)` fixing `haltingSubgroup` pointwise via `t`. -/
abbrev haltingHNN : Type :=
  HNNExtension (FreeGroup (Fin 2)) haltingSubgroup haltingSubgroup (MulEquiv.refl haltingSubgroup)

/-- `haltingHNN` is torsion-free because `FreeGroup (Fin 2)` is torsion-free and HNN extensions
preserve `IsMulTorsionFree`. -/
theorem isMulTorsionFree_haltingHNN : IsMulTorsionFree haltingHNN :=
  HNNExtension.isMulTorsionFree

/-- The 3-generator commutator relator `[t, b^e * a * b^(-e)]` in `FreeGroup (Fin 3)` (with
generators `0 ↦ a`, `1 ↦ b`, `2 ↦ t`). -/
@[expose] def haltingRelator (e : ℕ) : FreeGroup (Fin 3) :=
  let t : FreeGroup (Fin 3) := FreeGroup.of 2
  let c : FreeGroup (Fin 3) :=
    FreeGroup.of 1 ^ (e : ℤ) * FreeGroup.of 0 * FreeGroup.of 1 ^ (-(e : ℤ))
  t * c * t⁻¹ * c⁻¹

/-- The relator set `{haltingRelator e | e ∈ diagonalHaltingSet}` on 3 generators. -/
@[expose] def haltingRelators : Set (FreeGroup (Fin 3)) :=
  haltingRelator '' diagonalHaltingSet

private lemma computable_haltingRelator : Computable haltingRelator := by
  let a : FreeGroup (Fin 3) := FreeGroup.of 0
  let b : FreeGroup (Fin 3) := FreeGroup.of 1
  let t : FreeGroup (Fin 3) := FreeGroup.of 2
  have hmul := (FreeGroup.primrec₂_mul (α := Fin 3)).to_comp
  have hinv := (FreeGroup.primrec_inv (α := Fin 3)).to_comp
  have hpowStep : Computable₂ (fun (_ : ℕ) (p : ℕ × FreeGroup (Fin 3)) ↦ p.2 * b) :=
    Computable₂.mk <| hmul.comp (Computable.snd.comp Computable.snd) (Computable.const b)
  have hpow : Computable (fun e : ℕ ↦ b ^ e) :=
    (Computable.nat_rec Computable.id (Computable.const (1 : FreeGroup (Fin 3))) hpowStep).of_eq
      fun e ↦ by
        induction e with
        | zero => rfl
        | succ e ih => rw [pow_succ, ← ih]; rfl
  have hc : Computable (fun e : ℕ ↦
      FreeGroup.of (1 : Fin 3) ^ (e : ℤ) * FreeGroup.of 0 * FreeGroup.of 1 ^ (-(e : ℤ))) :=
    (hmul.comp (hmul.comp hpow (Computable.const a)) (hinv.comp hpow)).of_eq fun e ↦ by
      simp [a, b, zpow_neg]
  exact (hmul.comp (hmul.comp (hmul.comp (Computable.const t) hc) (Computable.const t⁻¹))
    (hinv.comp hc)).of_eq fun e ↦ rfl

/-- `haltingRelators` is recursively enumerable (`REPred`). -/
theorem rePred_haltingRelators : REPred (· ∈ haltingRelators) :=
  PaperLib.REPred.image PaperLib.Nat.Partrec.rePred_mem_diagonalHaltingSet
    computable_haltingRelator

/-- Canonical surjection from `FreeGroup (Fin 3)` onto `haltingHNN` sending `0 ↦ of a`,
`1 ↦ of b`, `2 ↦ t`. -/
@[expose] noncomputable def toHaltingHNN : FreeGroup (Fin 3) →* haltingHNN :=
  FreeGroup.lift fun i ↦
    if i = 0 then HNNExtension.of (FreeGroup.of 0)
    else if i = 1 then HNNExtension.of (FreeGroup.of 1)
    else HNNExtension.t

private lemma toHaltingHNN_haltingRelator (e : ℕ) :
    toHaltingHNN (haltingRelator e) =
      (HNNExtension.t (φ := MulEquiv.refl haltingSubgroup) : haltingHNN) *
        HNNExtension.of (haltingConj e) *
        (HNNExtension.t (φ := MulEquiv.refl haltingSubgroup))⁻¹ *
        (HNNExtension.of (haltingConj e))⁻¹ := by
  simp [haltingRelator, toHaltingHNN, haltingConj_def]

private noncomputable def ofHaltingHNN : haltingHNN →* PresentedGroup haltingRelators :=
  let a' : PresentedGroup haltingRelators := PresentedGroup.of 0
  let b' : PresentedGroup haltingRelators := PresentedGroup.of 1
  let t' : PresentedGroup haltingRelators := PresentedGroup.of 2
  let f : FreeGroup (Fin 2) →* PresentedGroup haltingRelators :=
    FreeGroup.lift fun i ↦ if i = 0 then a' else b'
  HNNExtension.lift f t' fun ⟨x, hx⟩ ↦ by
    change t' * f x = f x * t'
    have hle : haltingSubgroup ≤ (Subgroup.centralizer ({t'} : Set _)).comap f := by
      rw [haltingSubgroup, Subgroup.closure_le]
      rintro _ ⟨e, heK, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
      rintro _ rfl
      have hrel : PresentedGroup.mk haltingRelators (haltingRelator e) = 1 :=
        PresentedGroup.one_of_mem ⟨e, heK, rfl⟩
      have hfc : f (haltingConj e) = PresentedGroup.mk haltingRelators
          (FreeGroup.of 1 ^ (e : ℤ) * FreeGroup.of 0 * FreeGroup.of 1 ^ (-(e : ℤ))) := by
        simp only [haltingConj, map_mul, map_zpow, f, FreeGroup.lift_apply_of]
        rfl
      have hm : t' * f (haltingConj e) * t'⁻¹ * (f (haltingConj e))⁻¹ = 1 := by
        rw [hfc]; simpa [haltingRelator, t', PresentedGroup.of] using hrel
      exact mul_inv_eq_one.mp (by rw [← hm]; group)
    exact (Subgroup.mem_centralizer_iff.mp (hle hx)) t' rfl

private lemma toHaltingHNN_mem_haltingRelators :
    ∀ r ∈ haltingRelators, FreeGroup.lift (fun i : Fin 3 ↦
      if i = 0 then HNNExtension.of (FreeGroup.of 0)
      else if i = 1 then HNNExtension.of (FreeGroup.of 1)
      else (HNNExtension.t : haltingHNN)) r = 1 := by
  rintro _ ⟨e, heK, rfl⟩
  change toHaltingHNN (haltingRelator e) = 1
  have hcomm : Commute
      (HNNExtension.of (haltingConj e) : haltingHNN)
      (HNNExtension.t (φ := MulEquiv.refl haltingSubgroup)) :=
    HNNExtension.commute_of_t_iff_mem.mpr ((haltingConj_mem_closure_iff _ _).mpr heK)
  rw [toHaltingHNN_haltingRelator, hcomm.symm.eq]
  group

private lemma haltingHNN_left_inv :
    ofHaltingHNN.comp (PresentedGroup.toGroup toHaltingHNN_mem_haltingRelators) =
      MonoidHom.id (PresentedGroup haltingRelators) := by
  refine PresentedGroup.ext fun i ↦ ?_
  rw [MonoidHom.comp_apply, MonoidHom.id_apply, PresentedGroup.toGroup.of]
  fin_cases i <;> simp [ofHaltingHNN, PresentedGroup.of]

private lemma haltingHNN_right_inv :
    (PresentedGroup.toGroup toHaltingHNN_mem_haltingRelators).comp ofHaltingHNN =
      MonoidHom.id haltingHNN := by
  refine HNNExtension.hom_ext ?_ ?_
  · refine FreeGroup.ext_hom _ _ fun i ↦ ?_
    fin_cases i
    · change PresentedGroup.toGroup toHaltingHNN_mem_haltingRelators (PresentedGroup.of 0) = _
      rw [PresentedGroup.toGroup.of]; rfl
    · change PresentedGroup.toGroup toHaltingHNN_mem_haltingRelators (PresentedGroup.of 1) = _
      rw [PresentedGroup.toGroup.of]; rfl
  · change PresentedGroup.toGroup toHaltingHNN_mem_haltingRelators (PresentedGroup.of 2) = _
    rw [PresentedGroup.toGroup.of]; rfl

/-- `PresentedGroup haltingRelators` is isomorphic to the torsion-free HNN extension `haltingHNN`.
-/
noncomputable def haltingPresentedEquivHNN :
    PresentedGroup haltingRelators ≃* haltingHNN :=
  MonoidHom.toMulEquiv (PresentedGroup.toGroup toHaltingHNN_mem_haltingRelators) ofHaltingHNN
    haltingHNN_left_inv haltingHNN_right_inv

/-- Evaluation of `haltingPresentedEquivHNN` on `PresentedGroup.mk` recovers
`toHaltingHNN`. -/
@[simp, grind =]
theorem haltingPresentedEquivHNN_mk (w : FreeGroup (Fin 3)) :
    haltingPresentedEquivHNN (PresentedGroup.mk haltingRelators w) =
      toHaltingHNN w := by
  rw [haltingPresentedEquivHNN, MonoidHom.toMulEquiv_apply,
    PresentedGroup.toGroup_mk]
  rfl

/-- `PresentedGroup haltingRelators` is torsion-free. -/
theorem isMulTorsionFree_presentedGroup_haltingRelators :
    IsMulTorsionFree (PresentedGroup haltingRelators) := by
  have : IsMulTorsionFree haltingHNN := isMulTorsionFree_haltingHNN
  exact haltingPresentedEquivHNN.injective.isMulTorsionFree
    haltingPresentedEquivHNN.toMonoidHom

/-- The relator word `haltingRelator e` vanishes in `PresentedGroup haltingRelators` if and only
if `e ∈ diagonalHaltingSet`. -/
theorem haltingRelator_eq_one_iff (e : ℕ) :
    PresentedGroup.mk haltingRelators (haltingRelator e) = 1 ↔ e ∈ diagonalHaltingSet := by
  have he : ∀ w : FreeGroup (Fin 3),
      PresentedGroup.mk haltingRelators w = 1 ↔ toHaltingHNN w = 1 := fun w ↦ by
    rw [← map_eq_one_iff haltingPresentedEquivHNN
      haltingPresentedEquivHNN.injective,
      haltingPresentedEquivHNN_mk]
  rw [he, toHaltingHNN_haltingRelator]
  have hkey : (HNNExtension.t (φ := MulEquiv.refl haltingSubgroup) : haltingHNN) *
      HNNExtension.of (haltingConj e) *
      (HNNExtension.t (φ := MulEquiv.refl haltingSubgroup))⁻¹ *
      (HNNExtension.of (haltingConj e))⁻¹ = 1 ↔
      Commute (HNNExtension.of (haltingConj e) : haltingHNN)
        (HNNExtension.t (φ := MulEquiv.refl haltingSubgroup)) := by
    rw [mul_inv_eq_one, commute_iff_eq]
    exact ⟨fun h ↦ (mul_inv_eq_iff_eq_mul.mp h).symm,
      fun h ↦ mul_inv_eq_iff_eq_mul.mpr h.symm⟩
  rw [hkey]
  exact (HNNExtension.commute_of_t_iff_mem (g := haltingConj e)).trans
    (haltingConj_mem_closure_iff diagonalHaltingSet e)

end HaltingHNN

section WordProblem

/-- **Torsion-free finitely presented group with unsolvable word problem (presentation form)**:
there exist `m : ℕ` and a finite relator set `R ⊆ FreeGroup (Fin m)` such that
`IsMulTorsionFree (PresentedGroup R)` and `¬ PresentedGroup.HasSolvableWordProblem R`. -/
theorem exists_torsionFree_fp_unsolvable_wordProblem :
    ∃ (m : ℕ) (R : Set (FreeGroup (Fin m))),
      R.Finite ∧ IsMulTorsionFree (PresentedGroup R) ∧
      ¬ PresentedGroup.HasSolvableWordProblem R := by
  -- Step 1: Embed the torsion-free r.e. halting group into a torsion-free f.p. group ⟨F_m | R⟩.
  have : IsMulTorsionFree (PresentedGroup haltingRelators) :=
    isMulTorsionFree_presentedGroup_haltingRelators
  obtain ⟨H, _, _, hHtf, ι, hι⟩ :=
    exists_torsionFree_fp_embedding_of_rePred_relators rePred_haltingRelators
  obtain ⟨m, R, hRfin, ⟨eH⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := H)
  have hRtf : IsMulTorsionFree (PresentedGroup R) :=
    eH.symm.injective.isMulTorsionFree eH.symm.toMonoidHom
  refine ⟨m, R, hRfin, hRtf, fun hsolv ↦ ?_⟩
  -- Step 2: Lift the 3 generators along `F_3 → G_K ↪ H ≃* ⟨F_m | R⟩` to get a computable reduction.
  let φ : FreeGroup (Fin 3) →* PresentedGroup R :=
    eH.toMonoidHom.comp (ι.comp (PresentedGroup.mk haltingRelators))
  choose g hg using fun i : Fin 3 ↦ PresentedGroup.mk_surjective R (φ (FreeGroup.of i))
  let liftG : FreeGroup (Fin 3) →* FreeGroup (Fin m) := FreeGroup.lift g
  have hliftG_comp : Computable liftG := FreeGroup.computable_lift (Primrec.dom_finite g).to_comp
  have hcomm : (PresentedGroup.mk R).comp liftG = φ := by
    ext i; simp [liftG, hg]
  let red : ℕ → FreeGroup (Fin m) := liftG ∘ haltingRelator
  have hred_comp : Computable red := hliftG_comp.comp computable_haltingRelator
  -- Step 3: Many-one reduce the non-computable diagonal halting set to the word problem of `R`.
  have hiff : ∀ e : ℕ, e ∈ Nat.Partrec.diagonalHaltingSet ↔
      PresentedGroup.mk R (red e) = 1 := fun e ↦ by
    rw [← haltingRelator_eq_one_iff e]
    change PresentedGroup.mk haltingRelators (haltingRelator e) = 1 ↔
      PresentedGroup.mk R (liftG (haltingRelator e)) = 1
    rw [show PresentedGroup.mk R (liftG (haltingRelator e)) = φ (haltingRelator e) from
      DFunLike.congr_fun hcomm (haltingRelator e)]
    change PresentedGroup.mk haltingRelators (haltingRelator e) = 1 ↔
      eH (ι (PresentedGroup.mk haltingRelators (haltingRelator e))) = 1
    rw [map_eq_one_iff eH eH.injective, map_eq_one_iff ι hι]
  have hmany : ManyOneReducible (· ∈ Nat.Partrec.diagonalHaltingSet)
      (fun w : FreeGroup (Fin m) ↦ PresentedGroup.mk R w = 1) :=
    ⟨red, hred_comp, hiff⟩
  have hsolv' : ComputablePred (fun w : FreeGroup (Fin m) ↦ PresentedGroup.mk R w = 1) :=
    PresentedGroup.hasSolvableWordProblem_iff.mp hsolv
  have hKcomp : ComputablePred (· ∈ Nat.Partrec.diagonalHaltingSet) :=
    ComputablePred.computable_of_manyOneReducible hmany hsolv'
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred hKcomp

/-- **Torsion-free finitely presented group with unsolvable word problem (abstract group form)**:
there exists a nontrivial torsion-free finitely presented group `G` admitting a finite
presentation with unsolvable word problem. -/
theorem exists_torsionFree_fp_group_unsolvable_wordProblem :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (_ : Group.IsFinitelyPresented G)
      (_ : IsMulTorsionFree G) (m : ℕ) (R : Set (FreeGroup (Fin m))),
      R.Finite ∧ Nonempty (G ≃* PresentedGroup R) ∧
      ¬ PresentedGroup.HasSolvableWordProblem R := by
  obtain ⟨m, R, hRfin, hRtf, hUnsolv⟩ := exists_torsionFree_fp_unsolvable_wordProblem
  have : Finite R := hRfin.to_subtype
  have hnt : Nontrivial (PresentedGroup R) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hcomp : ComputablePred (fun w : FreeGroup (Fin m) ↦ PresentedGroup.mk R w = 1) := by
      classical
      exact Computable.computablePred ((Computable.const true).of_eq fun w ↦ by
        simp [Subsingleton.elim (PresentedGroup.mk R w) 1])
    exact hUnsolv (PresentedGroup.hasSolvableWordProblem_iff.mpr hcomp)
  exact ⟨PresentedGroup R, inferInstance, hnt, inferInstance, hRtf, m, R, hRfin,
    ⟨MulEquiv.refl _⟩, hUnsolv⟩

/-- Sharpness witness: `FreeGroup (Fin 2)` is a nontrivial torsion-free finitely presented group
with solvable word problem (`∅ : Set (FreeGroup (Fin 2))`). -/
theorem exists_fp_solvable_wordProblem_witness :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (_ : Group.IsFinitelyPresented G)
      (_ : IsMulTorsionFree G) (m : ℕ) (R : Set (FreeGroup (Fin m))),
      R.Finite ∧ Nonempty (G ≃* PresentedGroup R) ∧
      PresentedGroup.HasSolvableWordProblem R := by
  let R : Set (FreeGroup (Fin 2)) := ∅
  have hRfin : R.Finite := Set.finite_empty
  have : Finite R := hRfin.to_subtype
  have hsolv : PresentedGroup.HasSolvableWordProblem R := by
    rw [PresentedGroup.hasSolvableWordProblem_iff_computablePred_normalClosure]
    exact (Primrec.eq.comp Primrec.id (Primrec.const (1 : FreeGroup (Fin 2)))).computablePred.of_eq
      fun w ↦ by simp [R, Subgroup.mem_bot]
  have hnt : Nontrivial (PresentedGroup R) := by
    have : Nontrivial (FreeGroup (Fin 2)) := ⟨⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one _⟩⟩
    exact (PresentedGroup.emptyRelatorsEquiv (Fin 2)).symm.injective.nontrivial
  have htf : IsMulTorsionFree (PresentedGroup R) :=
    (PresentedGroup.emptyRelatorsEquiv (Fin 2)).injective.isMulTorsionFree
      (PresentedGroup.emptyRelatorsEquiv (Fin 2)).toMonoidHom
  exact ⟨PresentedGroup R, inferInstance, hnt, inferInstance, htf, 2, R, hRfin,
    ⟨MulEquiv.refl _⟩, hsolv⟩

end WordProblem

end HigmanEmbedding

end
