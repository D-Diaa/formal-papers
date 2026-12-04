/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Lie.HarishChandraModule
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.SimpleModule.Isotypic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Algebraic `K`-Type Isotypic Structure and Finite-Length `(𝔤, K)`-Modules

This module develops the algebraic `K`-type isotypic theory, finite `K`-type multiplicity bounds
for `K`-admissible modules, finite-length `(𝔤, K)`-module filtrations, and exact support and
block-diagonality characterizations for `K`-isotypic products, proved unconditionally under
standard Lean axioms:

1. **Isotypic submodules and evaluation isomorphism**: `kTypeIsotypicSubmodule`,
   `kTypeIsotypicSubrep`, `kTypeEvalMap`, surjectivity (`kTypeEvalMap_surjective`), injectivity
   over algebraically closed fields via Schur's lemma (`kTypeEvalMap_injective`), the canonical
   isomorphism `kTypeEvalEquiv : Hom_K(σ, π_K) ⊗_k W ≃ₗ[k] V_σ`, exact dimension formula
   (`finrank_kTypeIsotypicSubmodule`), and independence of distinct irreducible `K`-types
   (`iSupIndep_kTypeIsotypicSubmodule`).
2. **`K`-admissible finite multiplicities and finite-length `(𝔤, K)`-modules**: the finite
   `K`-type dimension theorem for `K`-admissible representations (`kAdmissible_finiteKTypes`),
   `(𝔤, K)`-submodules (`IsGKSubmodule`), irreducibility (`IsIrreducibleGKModule`), composition
   filtrations (`IsFiniteLengthGKModule`), and finite length of finite-dimensional
   `(𝔤, K)`-modules (`isFiniteLengthGKModule_of_finiteDimensional`).
3. **Isotypic products, support finiteness, and Schur block-diagonality**: characterization of
   `K`-finite vectors in products of pairwise inequivalent finite-dimensional isotypic blocks as
   finitely supported sequences (`mem_kFiniteSubmodule_pi_iff_finite_support`) and automatic
   block-diagonality of every purely algebraic `K`-intertwiner on the `K`-finite direct sum
   (`pi_intertwiner_apply_coord_eq`).

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, Boston, 2002, Chapters IV and VIII, ISBN 978-0-8176-4259-4, MR1920389,
  Zbl 1075.22501.
* N. R. Wallach, *Real Reductive Groups II*, Pure and Applied Mathematics 132-II, Academic Press,
  Boston, 1992, Chapter 11, ISBN 0-12-732961-7, MR1170566, Zbl 0785.22001.
-/

public section

open scoped BigOperators TensorProduct

namespace PaperLib.RepresentationTheory.Reductive.CasselmanWallach

universe u uK v w

/-! ### 1. `K`-Type Isotypic Submodules, Evaluation Isomorphism, and Independence -/

section IsotypicTheory

variable {k : Type u} {K : Type uK} {V : Type v} {W : Type w}
  [Field k] [Monoid K] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The `σ`-isotypic submodule of a `K`-representation `πK`, defined as the sum of the ranges of
all `K`-intertwining maps `σ → πK`. -/
@[expose] def kTypeIsotypicSubmodule (πK : Representation k K V)
    (σ : Representation k K W) : Submodule k V :=
  ⨆ f : Representation.IntertwiningMap σ πK, LinearMap.range f.toLinearMap

/-- Every value `f w` of an intertwining map `f : σ → πK` lies in `kTypeIsotypicSubmodule πK σ`. -/
theorem mem_kTypeIsotypicSubmodule_of_apply {πK : Representation k K V}
    {σ : Representation k K W} (f : Representation.IntertwiningMap σ πK) (w : W) :
    f w ∈ kTypeIsotypicSubmodule πK σ :=
  Submodule.mem_iSup_of_mem f ⟨w, rfl⟩

/-- The `σ`-isotypic submodule is `K`-invariant. -/
theorem apply_mem_kTypeIsotypicSubmodule (πK : Representation k K V)
    (σ : Representation k K W) (g : K) {v : V} (hv : v ∈ kTypeIsotypicSubmodule πK σ) :
    πK g v ∈ kTypeIsotypicSubmodule πK σ := by
  have hle : kTypeIsotypicSubmodule πK σ ≤
      (kTypeIsotypicSubmodule πK σ).comap (πK g) := by
    refine iSup_le fun f ↦ ?_
    rintro _ ⟨w, rfl⟩
    change πK g (f w) ∈ kTypeIsotypicSubmodule πK σ
    rw [← f.isIntertwining _ _ g w]
    exact mem_kTypeIsotypicSubmodule_of_apply f (σ g w)
  exact hle hv

/-- The `σ`-isotypic subrepresentation of `πK`. -/
@[expose] def kTypeIsotypicSubrep (πK : Representation k K V)
    (σ : Representation k K W) : Subrepresentation πK where
  toSubmodule := kTypeIsotypicSubmodule πK σ
  apply_mem_toSubmodule g _ hv := apply_mem_kTypeIsotypicSubmodule πK σ g hv

/-- Every `K`-intertwining map sends the `σ`-isotypic submodule of the source into the
`σ`-isotypic submodule of the target. -/
theorem map_mem_kTypeIsotypicSubmodule {V' : Type*} [AddCommGroup V'] [Module k V']
    {π₁ : Representation k K V} {π₂ : Representation k K V'}
    (f : Representation.IntertwiningMap π₁ π₂) (σ : Representation k K W) {v : V}
    (hv : v ∈ kTypeIsotypicSubmodule π₁ σ) :
    f v ∈ kTypeIsotypicSubmodule π₂ σ := by
  have hle : kTypeIsotypicSubmodule π₁ σ ≤
      (kTypeIsotypicSubmodule π₂ σ).comap f.toLinearMap := by
    refine iSup_le fun φ ↦ ?_
    rintro _ ⟨w, rfl⟩
    exact mem_kTypeIsotypicSubmodule_of_apply (f.comp φ) w
  exact hle hv

/-- Canonical `k`-linear evaluation map `Hom_K(σ, πK) ⊗[k] W →ₗ[k] kTypeIsotypicSubmodule πK σ`
sending `f ⊗ₜ w` to `f w`. -/
@[expose] noncomputable def kTypeEvalMap (πK : Representation k K V)
    (σ : Representation k K W) :
    Representation.IntertwiningMap σ πK ⊗[k] W →ₗ[k] kTypeIsotypicSubmodule πK σ :=
  TensorProduct.lift <|
    LinearMap.mk₂ k
      (fun f w ↦ ⟨f w, mem_kTypeIsotypicSubmodule_of_apply f w⟩)
      (fun _ _ _ ↦ Subtype.ext rfl)
      (fun _ _ _ ↦ Subtype.ext rfl)
      (fun f _ _ ↦ Subtype.ext (map_add f _ _))
      (fun c f w ↦ Subtype.ext (map_smul f c w))

/-- Action of `kTypeEvalMap` on pure tensors. -/
@[simp]
theorem kTypeEvalMap_tmul (πK : Representation k K V) (σ : Representation k K W)
    (f : Representation.IntertwiningMap σ πK) (w : W) :
    (kTypeEvalMap πK σ (f ⊗ₜ[k] w) : V) = f w :=
  rfl

/-- The canonical evaluation map `kTypeEvalMap πK σ` is always surjective onto the `σ`-isotypic
submodule. -/
theorem kTypeEvalMap_surjective (πK : Representation k K V) (σ : Representation k K W) :
    Function.Surjective (kTypeEvalMap πK σ) := by
  intro ⟨v, hv⟩
  suffices hle : kTypeIsotypicSubmodule πK σ ≤
      (LinearMap.range (kTypeEvalMap πK σ)).map (kTypeIsotypicSubmodule πK σ).subtype by
    obtain ⟨⟨x, hx⟩, ⟨t, ht⟩, hEq⟩ := hle hv
    refine ⟨t, Subtype.ext ?_⟩
    simpa [ht] using hEq
  refine iSup_le fun f ↦ ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨⟨f w, mem_kTypeIsotypicSubmodule_of_apply f w⟩, ⟨f ⊗ₜ[k] w, Subtype.ext rfl⟩, rfl⟩

private lemma fin_intertwiner_sum_eq_zero_imp [IsAlgClosed k] [FiniteDimensional k W]
    {πK : Representation k K V} {σ : Representation k K W} [hσ : σ.IsIrreducible] :
    ∀ (n : ℕ) (f : Fin n → Representation.IntertwiningMap σ πK),
      LinearIndependent k f →
      ∀ (w : Fin n → W), (∑ i : Fin n, f i (w i)) = 0 → ∀ i : Fin n, w i = 0
  | 0, _, _, _, _ => fun i ↦ Fin.elim0 i
  | n + 1, f, hind, w, hsum => by
      let f' : Fin n → Representation.IntertwiningMap σ πK := fun i ↦ f i.castSucc
      have hind' : LinearIndependent k f' :=
        hind.comp Fin.castSucc (Fin.castSucc_injective n)
      let S : Subrepresentation πK :=
        { toSubmodule := ⨆ i : Fin n, LinearMap.range (f' i).toLinearMap
          apply_mem_toSubmodule g _ hv := by
            have hle : (⨆ i : Fin n, LinearMap.range (f' i).toLinearMap) ≤
                (⨆ i : Fin n, LinearMap.range (f' i).toLinearMap).comap (πK g) := by
              refine iSup_le fun i ↦ ?_
              rintro _ ⟨x, rfl⟩
              change πK g (f' i x) ∈ ⨆ j : Fin n, LinearMap.range (f' j).toLinearMap
              rw [← (f' i).isIntertwining _ _ g x]
              exact Submodule.mem_iSup_of_mem i ⟨σ g x, rfl⟩
            exact hle hv }
      let pre : Subrepresentation σ :=
        { toSubmodule := S.toSubmodule.comap (f (Fin.last n)).toLinearMap
          apply_mem_toSubmodule g x hx := by
            change f (Fin.last n) (σ g x) ∈ S.toSubmodule
            rw [(f (Fin.last n)).isIntertwining _ _ g x]
            exact S.apply_mem_toSubmodule g hx }
      rcases eq_bot_or_eq_top pre with hbot | htop
      · have hmem : f (Fin.last n) (w (Fin.last n)) ∈ S.toSubmodule := by
          have hlast : f (Fin.last n) (w (Fin.last n)) = -∑ i : Fin n, f' i (w i.castSucc) := by
            rw [Fin.sum_univ_castSucc] at hsum
            exact eq_neg_of_add_eq_zero_right hsum
          rw [hlast]
          exact S.toSubmodule.neg_mem
            (Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨w i.castSucc, rfl⟩)
        have hwlast : w (Fin.last n) = 0 := by
          have h0 : w (Fin.last n) ∈ pre.toSubmodule := hmem
          rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at h0
          exact h0
        have hsum' : ∑ i : Fin n, f' i (w i.castSucc) = 0 := by
          rw [Fin.sum_univ_castSucc, hwlast, map_zero, add_zero] at hsum
          exact hsum
        have hrest := fin_intertwiner_sum_eq_zero_imp n f' hind' (fun i ↦ w i.castSucc) hsum'
        intro i
        refine Fin.lastCases hwlast (fun j ↦ hrest j) i
      · exfalso
        let Φ : (Fin n → W) →ₗ[k] S.toSubmodule :=
          { toFun := fun x ↦
              ⟨∑ i : Fin n, f' i (x i),
                Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨x i, rfl⟩⟩
            map_add' := fun x y ↦ Subtype.ext <| by simp [map_add, Finset.sum_add_distrib]
            map_smul' := fun c x ↦ Subtype.ext <| by simp [map_smul, Finset.smul_sum] }
        have hΦ_inj : Function.Injective Φ := fun x y hxy ↦ by
          have hsub : ∑ i : Fin n, f' i (x i - y i) = 0 := by
            have hv := congrArg Subtype.val hxy
            change (∑ i : Fin n, f' i (x i)) = ∑ i : Fin n, f' i (y i) at hv
            rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hv
            simpa only [map_sub] using hv
          funext i
          exact sub_eq_zero.mp (fin_intertwiner_sum_eq_zero_imp n f' hind' _ hsub i)
        have hΦ_surj : Function.Surjective Φ := by
          intro ⟨y, hy⟩
          have hle : S.toSubmodule ≤ (LinearMap.range Φ).map S.toSubmodule.subtype := by
            refine iSup_le fun i ↦ ?_
            rintro _ ⟨u, rfl⟩
            refine ⟨⟨f' i u, Submodule.mem_iSup_of_mem i ⟨u, rfl⟩⟩,
              ⟨Pi.single i u, Subtype.ext ?_⟩, rfl⟩
            classical
            change (∑ j : Fin n, f' j (Pi.single (M := fun _ : Fin n ↦ W) i u j)) = f' i u
            rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
              (fun h ↦ (h (Finset.mem_univ i)).elim)]
            simp
          obtain ⟨⟨z, hz⟩, ⟨x, hx⟩, hEq⟩ := hle hy
          exact ⟨x, Subtype.ext (by simpa [hx] using hEq)⟩
        let eΦ : (Fin n → W) ≃ₗ[k] S.toSubmodule := LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
        have hmem_last : ∀ x : W, f (Fin.last n) x ∈ S.toSubmodule := fun x ↦ by
          have hx : x ∈ pre.toSubmodule := by rw [htop]; trivial
          exact hx
        let α : Fin n → Representation.IntertwiningMap σ σ := fun i ↦
          { toLinearMap :=
              { toFun := fun x ↦ (eΦ.symm ⟨f (Fin.last n) x, hmem_last x⟩) i
                map_add' := fun x y ↦ by
                  have h := map_add eΦ.symm ⟨f (Fin.last n) x, hmem_last x⟩
                    ⟨f (Fin.last n) y, hmem_last y⟩
                  simpa [map_add] using congrArg (fun u : Fin n → W ↦ u i) h
                map_smul' := fun c x ↦ by
                  have h := map_smul eΦ.symm c ⟨f (Fin.last n) x, hmem_last x⟩
                  simpa [map_smul] using congrArg (fun u : Fin n → W ↦ u i) h }
            isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
              have hEq : eΦ.symm ⟨f (Fin.last n) (σ g x), hmem_last (σ g x)⟩ =
                  fun j ↦ σ g ((eΦ.symm ⟨f (Fin.last n) x, hmem_last x⟩) j) := by
                apply eΦ.injective
                apply Subtype.ext
                rw [eΦ.apply_symm_apply]
                change f (Fin.last n) (σ g x) =
                  ∑ j : Fin n, f' j (σ g ((eΦ.symm ⟨f (Fin.last n) x, hmem_last x⟩) j))
                have hbase := congrArg Subtype.val
                  (eΦ.apply_symm_apply ⟨f (Fin.last n) x, hmem_last x⟩)
                change (∑ j : Fin n, f' j ((eΦ.symm ⟨f (Fin.last n) x, hmem_last x⟩) j)) =
                  f (Fin.last n) x at hbase
                conv_lhs => rw [(f (Fin.last n)).isIntertwining _ _ g x, ← hbase, map_sum]
                exact Finset.sum_congr rfl fun j _ ↦ ((f' j).isIntertwining _ _ g _).symm
              exact congrArg (fun u : Fin n → W ↦ u i) hEq }
        have hschur : ∀ i : Fin n, ∃ c : k, ∀ x : W, α i x = c • x := fun i ↦ by
          obtain ⟨c, hc⟩ :=
            (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
              (ρ := σ)).2 (α i)
          exact ⟨c, fun x ↦ by
            have hx := congrArg (fun φ : Representation.IntertwiningMap σ σ ↦ φ x) hc
            simpa [Algebra.algebraMap_eq_smul_one] using hx.symm⟩
        choose c hc using hschur
        have hcomb : f (Fin.last n) = ∑ i : Fin n, c i • f' i := by
          apply Representation.IntertwiningMap.ext
          apply LinearMap.ext
          intro x
          have hbase := congrArg Subtype.val (eΦ.apply_symm_apply ⟨f (Fin.last n) x, hmem_last x⟩)
          change (∑ i : Fin n, f' i ((eΦ.symm ⟨f (Fin.last n) x, hmem_last x⟩) i)) =
            f (Fin.last n) x at hbase
          change f (Fin.last n) x = (∑ i : Fin n, c i • f' i) x
          rw [← hbase]
          change (∑ i : Fin n, f' i (α i x)) = _
          rw [Representation.IntertwiningMap.sum_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hc i x, map_smul]
          rfl
        have hrel := (Fintype.linearIndependent_iff.mp hind)
          (Fin.lastCases (-1 : k) c) (by
            rw [Fin.sum_univ_castSucc, Fin.lastCases_last, neg_one_smul]
            simp only [Fin.lastCases_castSucc]
            rw [hcomb]
            change (∑ i : Fin n, c i • f' i) + -(∑ i : Fin n, c i • f' i) = 0
            exact add_neg_cancel _)
          (Fin.last n)
        rw [Fin.lastCases_last] at hrel
        exact neg_ne_zero.mpr one_ne_zero hrel

/-- Over an algebraically closed field, `kTypeEvalMap πK σ` is injective for every
finite-dimensional irreducible `K`-representation `σ`. -/
theorem kTypeEvalMap_injective [IsAlgClosed k] [FiniteDimensional k W]
    (πK : Representation k K V) (σ : Representation k K W) [σ.IsIrreducible] :
    Function.Injective (kTypeEvalMap πK σ) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro t ht
  let b := Module.Basis.ofVectorSpace k (Representation.IntertwiningMap σ πK)
  have hexpand : ∀ u : Representation.IntertwiningMap σ πK ⊗[k] W,
      ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex k (Representation.IntertwiningMap σ πK)))
        (w : Module.Basis.ofVectorSpaceIndex k (Representation.IntertwiningMap σ πK) → W),
        u = ∑ i ∈ s, b i ⊗ₜ[k] w i := fun u ↦ by
    refine TensorProduct.inductionOn u ?_ ?_
    · intro f x
      refine ⟨(b.repr f).support, fun i ↦ (b.repr f i) • x, ?_⟩
      conv_lhs => rw [← b.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.smul_tmul]
    · intro u₁ u₂ ih₁ ih₂
      obtain ⟨s₁, w₁, rfl⟩ := ih₁
      obtain ⟨s₂, w₂, rfl⟩ := ih₂
      refine ⟨s₁ ∪ s₂,
        fun i ↦ (if i ∈ s₁ then w₁ i else 0) + (if i ∈ s₂ then w₂ i else 0), ?_⟩
      simp_rw [TensorProduct.tmul_add, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left (fun i _ hi ↦ by simp [hi])]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      · rw [← Finset.sum_subset Finset.subset_union_right (fun i _ hi ↦ by simp [hi])]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  obtain ⟨s, w, ht_eq⟩ := hexpand t
  let n := s.card
  let eqv : Fin n ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let f : Fin n → Representation.IntertwiningMap σ πK := fun j ↦ b (eqv j).1
  have hfind : LinearIndependent k f :=
    b.linearIndependent.comp (fun j : Fin n ↦ (eqv j).1)
      (Subtype.val_injective.comp eqv.injective)
  have hsum : ∑ j : Fin n, f j (w (eqv j).1) = 0 := by
    have hval := congrArg Subtype.val ht
    rw [ht_eq, map_sum, Submodule.coe_sum] at hval
    have hrew : (∑ i ∈ s, (kTypeEvalMap πK σ (b i ⊗ₜ[k] w i) : V)) =
        ∑ j : Fin n, f j (w (eqv j).1) := by
      rw [← Finset.sum_attach s]
      exact (Fintype.sum_equiv eqv _ _ fun _ ↦ rfl).symm
    rw [hrew] at hval
    exact hval
  have hzero := fin_intertwiner_sum_eq_zero_imp n f hfind (fun j ↦ w (eqv j).1) hsum
  rw [ht_eq]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hw0 : w i = 0 := by
    simpa using hzero (eqv.symm ⟨i, hi⟩)
  rw [hw0, TensorProduct.tmul_zero]

/-- Canonical `k`-linear isomorphism `Hom_K(σ, πK) ⊗[k] W ≃ₗ[k] kTypeIsotypicSubmodule πK σ` for
any finite-dimensional irreducible `K`-representation `σ` over an algebraically closed field. -/
@[expose] noncomputable def kTypeEvalEquiv [IsAlgClosed k] [FiniteDimensional k W]
    (πK : Representation k K V) (σ : Representation k K W) [σ.IsIrreducible] :
    Representation.IntertwiningMap σ πK ⊗[k] W ≃ₗ[k] kTypeIsotypicSubmodule πK σ :=
  LinearEquiv.ofBijective (kTypeEvalMap πK σ)
    ⟨kTypeEvalMap_injective πK σ, kTypeEvalMap_surjective πK σ⟩

/-- Exact dimension formula for the `σ`-isotypic component of a `K`-representation over an
algebraically closed field. -/
theorem finrank_kTypeIsotypicSubmodule [IsAlgClosed k] [FiniteDimensional k W]
    (πK : Representation k K V) (σ : Representation k K W) [σ.IsIrreducible] :
    Module.finrank k (kTypeIsotypicSubmodule πK σ) =
      Module.finrank k (Representation.IntertwiningMap σ πK) * Module.finrank k W := by
  rw [← (kTypeEvalEquiv πK σ).finrank_eq, Module.finrank_tensorProduct]

private lemma asSubmodule_kTypeIsotypicSubrep_eq (πK : Representation k K V)
    (σ : Representation k K W) [σ.IsIrreducible] :
    (kTypeIsotypicSubrep πK σ).asSubmodule =
      isotypicComponent (MonoidAlgebra k K) πK.asModule σ.asModule := by
  have _ : IsSimpleModule (MonoidAlgebra k K) σ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule σ).mp inferInstance
  apply le_antisymm
  · intro x hx
    have hle : kTypeIsotypicSubmodule πK σ ≤
        (isotypicComponent (MonoidAlgebra k K) πK.asModule σ.asModule).restrictScalars k := by
      refine iSup_le fun f ↦ ?_
      rintro _ ⟨w, rfl⟩
      by_cases hf : f = 0
      · subst hf; exact Submodule.zero_mem _
      · have hfinj : Function.Injective f :=
          (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
        let g := Representation.IntertwiningMap.equivLinearMapAsModule σ πK f
        have hginj : Function.Injective g := hfinj
        have he : Nonempty ((LinearMap.range g) ≃ₗ[MonoidAlgebra k K] σ.asModule) :=
          ⟨(LinearEquiv.ofInjective g hginj).symm⟩
        exact le_sSup (s := {m : Submodule (MonoidAlgebra k K) πK.asModule |
          Nonempty (m ≃ₗ[MonoidAlgebra k K] σ.asModule)}) he ⟨w, rfl⟩
    exact hle hx
  · refine sSup_le fun m ⟨e⟩ ↦ ?_
    let g : σ.asModule →ₗ[MonoidAlgebra k K] πK.asModule := m.subtype.comp e.symm.toLinearMap
    let f : Representation.IntertwiningMap σ πK :=
      (Representation.IntertwiningMap.equivLinearMapAsModule σ πK).symm g
    intro x hx
    have hfx : f (e ⟨x, hx⟩) = x := by
      change g (e ⟨x, hx⟩) = x
      simp [g]
    change x ∈ kTypeIsotypicSubmodule πK σ
    rw [← hfx]
    exact mem_kTypeIsotypicSubmodule_of_apply f _

/-- Distinct pairwise inequivalent irreducible `K`-types have independent isotypic components
inside any `K`-representation `πK`. -/
theorem iSupIndep_kTypeIsotypicSubmodule {ι : Type*} {Wι : ι → Type w}
    [∀ i, AddCommGroup (Wι i)] [∀ i, Module k (Wι i)]
    (πK : Representation k K V) (σ : ∀ i, Representation k K (Wι i))
    [∀ i, (σ i).IsIrreducible]
    (hineq : Pairwise fun i j ↦ IsEmpty (Representation.Equiv (σ i) (σ j))) :
    iSupIndep fun i ↦ kTypeIsotypicSubmodule πK (σ i) := by
  classical
  let M : ι → Submodule (MonoidAlgebra k K) πK.asModule :=
    fun i ↦ isotypicComponent (MonoidAlgebra k K) πK.asModule (σ i).asModule
  have hM_indep : iSupIndep M := by
    intro i
    by_cases hMi_bot : M i = ⊥
    · simp [hMi_bot]
    · have _ : IsSimpleModule (MonoidAlgebra k K) (σ i).asModule :=
        (Representation.irreducible_iff_isSimpleModule_asModule (σ i)).mp inferInstance
      have hMi_mem : M i ∈ isotypicComponents (MonoidAlgebra k K) πK.asModule := by
        have hss : IsSemisimpleModule (MonoidAlgebra k K) (M i) := inferInstance
        obtain ⟨S, hSle, _⟩ :=
          (IsSemisimpleModule.eq_bot_or_exists_simple_le (M i)).resolve_left hMi_bot
        have ⟨e⟩ := isIsotypicOfType_submodule_iff.mp
          (IsIsotypicOfType.isotypicComponent (MonoidAlgebra k K) πK.asModule (σ i).asModule)
          S hSle
        exact ⟨S, inferInstance, e.isotypicComponent_eq.symm⟩
      have hsub : (⨆ (j : ι) (_ : j ≠ i), M j) ≤
          sSup (isotypicComponents (MonoidAlgebra k K) πK.asModule \ {M i}) := by
        refine iSup₂_le fun j hji ↦ ?_
        by_cases hMj_bot : M j = ⊥
        · simp [hMj_bot]
        · have _ : IsSimpleModule (MonoidAlgebra k K) (σ j).asModule :=
            (Representation.irreducible_iff_isSimpleModule_asModule (σ j)).mp inferInstance
          have hss_j : IsSemisimpleModule (MonoidAlgebra k K) (M j) := inferInstance
          obtain ⟨Sj, hSjle, _⟩ :=
            (IsSemisimpleModule.eq_bot_or_exists_simple_le (M j)).resolve_left hMj_bot
          have ⟨ej⟩ := isIsotypicOfType_submodule_iff.mp
            (IsIsotypicOfType.isotypicComponent (MonoidAlgebra k K) πK.asModule (σ j).asModule)
            Sj hSjle
          have hMj_mem : M j ∈ isotypicComponents (MonoidAlgebra k K) πK.asModule :=
            ⟨Sj, inferInstance, ej.isotypicComponent_eq.symm⟩
          have hMj_ne : M j ≠ M i := fun hEq ↦ by
            have hSjle' : Sj ≤ M i := hEq ▸ hSjle
            have ⟨ei⟩ := isIsotypicOfType_submodule_iff.mp
              (IsIsotypicOfType.isotypicComponent (MonoidAlgebra k K) πK.asModule (σ i).asModule)
              Sj hSjle'
            have eij : (σ j).asModule ≃ₗ[MonoidAlgebra k K] (σ i).asModule := ej.symm.trans ei
            let f_ij : Representation.IntertwiningMap (σ j) (σ i) :=
              (Representation.IntertwiningMap.equivLinearMapAsModule (σ j) (σ i)).symm
                eij.toLinearMap
            let eq_ij : Representation.Equiv (σ j) (σ i) :=
              { toLinearEquiv :=
                  { toLinearMap := f_ij.toLinearMap
                    invFun := ((Representation.IntertwiningMap.equivLinearMapAsModule (σ i)
                      (σ j)).symm eij.symm.toLinearMap)
                    left_inv := fun x ↦ eij.symm_apply_apply x
                    right_inv := fun y ↦ eij.apply_symm_apply y }
                isIntertwining' := f_ij.isIntertwining' }
            exact (hineq hji).false eq_ij
          exact le_sSup ⟨hMj_mem, hMj_ne⟩
      exact (sSupIndep_isotypicComponents (MonoidAlgebra k K) πK.asModule hMi_mem).mono_right hsub
  have hsub_eq : ∀ j : ι, (kTypeIsotypicSubrep πK (σ j)).asSubmodule = M j :=
    fun j ↦ asSubmodule_kTypeIsotypicSubrep_eq πK (σ j)
  intro i
  rw [disjoint_iff]
  refine eq_bot_iff.mpr fun v hv ↦ ?_
  have h1 : (v : πK.asModule) ∈ M i :=
    hsub_eq i ▸ (hv.1 : (v : πK.asModule) ∈ (kTypeIsotypicSubrep πK (σ i)).asSubmodule)
  have h2 : (v : πK.asModule) ∈ ⨆ (j : ι) (_ : j ≠ i), M j := by
    have hle : (⨆ (j : ι) (_ : j ≠ i), kTypeIsotypicSubmodule πK (σ j)) ≤
        (⨆ (j : ι) (_ : j ≠ i), M j).restrictScalars k := by
      refine iSup₂_le fun j hji ↦ ?_
      intro u hu
      exact (le_iSup₂ (f := fun j (_ : j ≠ i) ↦ M j) j hji)
        (hsub_eq j ▸ (hu : (u : πK.asModule) ∈ (kTypeIsotypicSubrep πK (σ j)).asSubmodule))
    exact hle hv.2
  have h0 : (v : πK.asModule) ∈ M i ⊓ ⨆ (j : ι) (_ : j ≠ i), M j := ⟨h1, h2⟩
  rw [(hM_indep i).eq_bot] at h0
  exact h0

/-- **Finite `K`-Type Multiplicity and Isotypic Dimension for `K`-Admissible Modules**: for every
`K`-admissible representation `πK` over an algebraically closed field `k` and every
finite-dimensional irreducible `K`-representation `σ` on `W`, both `Hom_K(σ, πK)` and the
`σ`-isotypic component `kTypeIsotypicSubmodule πK σ` are finite-dimensional, with exact dimension
`dim_k(V_σ) = dim_k(Hom_K(σ, πK)) * dim_k(W)`. -/
theorem kAdmissible_finiteKTypes [IsAlgClosed k] [FiniteDimensional k W]
    {πK : Representation k K V} (hadm : LieModule.IsKAdmissible πK)
    (σ : Representation k K W) [σ.IsIrreducible] :
    FiniteDimensional k (Representation.IntertwiningMap σ πK) ∧
    FiniteDimensional k (kTypeIsotypicSubmodule πK σ) ∧
    Module.finrank k (kTypeIsotypicSubmodule πK σ) =
      Module.finrank k (Representation.IntertwiningMap σ πK) * Module.finrank k W := by
  have _ : FiniteDimensional k (Representation.IntertwiningMap σ πK) :=
    hadm.finiteDimensional_intertwiningMap σ
  have hfin_iso : FiniteDimensional k (kTypeIsotypicSubmodule πK σ) :=
    Module.Finite.equiv (kTypeEvalEquiv πK σ)
  exact ⟨inferInstance, hfin_iso, finrank_kTypeIsotypicSubmodule πK σ⟩

/-- A `k`-submodule `S ≤ V` is a **`(𝔤, K)`-submodule** if it is stable under both `𝔤` and `K`. -/
@[expose] def IsGKSubmodule (𝔤 : Type*) [LieRing 𝔤] [LieRingModule 𝔤 V]
    (πK : Representation k K V) (S : Submodule k V) : Prop :=
  (∀ (X : 𝔤), ∀ v ∈ S, ⁅X, v⁆ ∈ S) ∧ (∀ (g : K), ∀ v ∈ S, πK g v ∈ S)

/-- A `(𝔤, K)`-module is **irreducible** if it is nontrivial and has no proper nonzero
`(𝔤, K)`-submodules. -/
@[expose] def IsIrreducibleGKModule (𝔤 : Type*) [LieRing 𝔤] [LieRingModule 𝔤 V]
    (πK : Representation k K V) : Prop :=
  Nontrivial V ∧ ∀ S : Submodule k V, IsGKSubmodule 𝔤 πK S → S = ⊥ ∨ S = ⊤

/-- A `(𝔤, K)`-module has **finite length** if it admits a finite composition series of
`(𝔤, K)`-submodules `0 = F 0 < F 1 < ... < F n = ⊤` with no strictly intermediate
`(𝔤, K)`-submodules. -/
@[expose] def IsFiniteLengthGKModule (𝔤 : Type*) [LieRing 𝔤] [LieRingModule 𝔤 V]
    (πK : Representation k K V) : Prop :=
  ∃ (n : ℕ) (F : Fin (n + 1) → Submodule k V),
    F 0 = ⊥ ∧ F (Fin.last n) = ⊤ ∧ Monotone F ∧ (∀ i, IsGKSubmodule 𝔤 πK (F i)) ∧
    ∀ i : Fin n, F i.castSucc < F i.succ ∧
      ∀ S : Submodule k V, IsGKSubmodule 𝔤 πK S →
        F i.castSucc ≤ S → S ≤ F i.succ → S = F i.castSucc ∨ S = F i.succ

private lemma isFiniteLengthGKModule_aux {𝔤 : Type*} [LieRing 𝔤]
    [LieRingModule 𝔤 V] (πK : Representation k K V) [FiniteDimensional k V] :
    ∀ (d : ℕ) (U : Submodule k V), IsGKSubmodule 𝔤 πK U → Module.finrank k U = d →
      ∃ (n : ℕ) (F : Fin (n + 1) → Submodule k V),
        F 0 = ⊥ ∧ F (Fin.last n) = U ∧ Monotone F ∧ (∀ i, IsGKSubmodule 𝔤 πK (F i)) ∧
        ∀ i : Fin n, F i.castSucc < F i.succ ∧
          ∀ S : Submodule k V, IsGKSubmodule 𝔤 πK S →
            F i.castSucc ≤ S → S ≤ F i.succ → S = F i.castSucc ∨ S = F i.succ := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro U hU hd
    by_cases hbot : U = ⊥
    · refine ⟨0, fun _ ↦ ⊥, rfl, hbot.symm, monotone_const, fun _ ↦
        ⟨fun _ _ hv ↦ by rw [Submodule.mem_bot] at hv; subst hv; simp,
         fun _ _ hv ↦ by rw [Submodule.mem_bot] at hv; subst hv; simp⟩, fun i ↦ Fin.elim0 i⟩
    · by_cases hmin : ∀ S : Submodule k V, IsGKSubmodule 𝔤 πK S → S ≤ U → S = ⊥ ∨ S = U
      · refine ⟨1, ![⊥, U], rfl, rfl, ?_, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all
        · intro i
          fin_cases i
          · exact ⟨fun _ _ hv ↦ by
              change _ ∈ (⊥ : Submodule k V) at hv ⊢
              rw [Submodule.mem_bot] at hv; subst hv; simp,
              fun _ _ hv ↦ by
              change _ ∈ (⊥ : Submodule k V) at hv ⊢
              rw [Submodule.mem_bot] at hv; subst hv; simp⟩
          · exact hU
        · intro i
          fin_cases i
          exact ⟨bot_lt_iff_ne_bot.mpr hbot, fun S hS _ hSU ↦ hmin S hS hSU⟩
      · push Not at hmin
        let P : ℕ → Prop := fun m ↦ m < d ∧ ∃ M : Submodule k V,
          IsGKSubmodule 𝔤 πK M ∧ M < U ∧ Module.finrank k M = m
        have hex : ∃ m, P m := by
          obtain ⟨S, hS, hSU, _, hSneU⟩ := hmin
          have hSlt : S < U := lt_of_le_of_ne hSU hSneU
          exact ⟨Module.finrank k S, hd ▸ Submodule.finrank_lt_finrank_of_lt hSlt, S, hS, hSlt, rfl⟩
        let m₀ : ℕ := Finset.max' ((Finset.range d).filter fun m ↦ P m) <| by
          obtain ⟨m, hm⟩ := hex
          exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm.1, hm⟩⟩
        have hm₀ : P m₀ := (Finset.mem_filter.mp (Finset.max'_mem _ _)).2
        obtain ⟨hm₀_lt, M, hM_gk, hMU, hm₀_eq⟩ := hm₀
        obtain ⟨n, F, hF0, hFlast, hFmono, hFgk, hFstep⟩ := ih m₀ hm₀_lt M hM_gk hm₀_eq
        refine ⟨n + 1, Fin.snoc F U, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [Fin.snoc] using hF0
        · simp [Fin.snoc_last]
        · intro i j hij
          induction i using Fin.lastCases with
          | last =>
            have hj : j = Fin.last (n + 1) := le_antisymm (Fin.le_last j) hij
            rw [hj]
          | cast i' =>
            induction j using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              exact (hFmono (Fin.le_last i')).trans (hFlast.symm ▸ hMU.le)
            | cast j' =>
              simp only [Fin.snoc_castSucc]
              exact hFmono (Fin.castSucc_le_castSucc_iff.mp hij)
        · intro i
          refine Fin.lastCases (by simpa using hU) (fun i' ↦ by simpa using hFgk i') i
        · intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [Fin.snoc_castSucc, hFlast, Fin.succ_last, Fin.snoc_last]
            refine ⟨hMU, fun S hS hMS hSU ↦ ?_⟩
            by_cases hSU' : S = U
            · exact Or.inr hSU'
            · left
              have hSlt : S < U := lt_of_le_of_ne hSU hSU'
              have hS_fin : Module.finrank k S < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hSlt
              have hS_le : Module.finrank k S ≤ m₀ :=
                Finset.le_max' _ _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr hS_fin, hS_fin, S, hS, hSlt, rfl⟩)
              exact (Submodule.eq_of_le_of_finrank_le hMS (hm₀_eq ▸ hS_le)).symm
          · simp only [Fin.snoc_castSucc, ← Fin.castSucc_succ]
            exact hFstep j

/-- Every finite-dimensional `(𝔤, K)`-module has finite length. -/
theorem isFiniteLengthGKModule_of_finiteDimensional {𝔤 : Type*} [LieRing 𝔤]
    [LieRingModule 𝔤 V] (πK : Representation k K V) [FiniteDimensional k V] :
    IsFiniteLengthGKModule 𝔤 πK :=
  isFiniteLengthGKModule_aux πK (Module.finrank k (⊤ : Submodule k V)) ⊤
    ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩ rfl

end IsotypicTheory

/-! ### 2. `K`-Isotypic Products, Support Finiteness, and Schur Block-Diagonality -/

section IsotypicProducts

/-- The `k`-submodule of finitely supported tuples in a product `∀ i : I, W i`. -/
@[expose] def piFiniteSupportSubmodule (k : Type u) [Field k] {I : Type*} (W : I → Type*)
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] :
    Submodule k (∀ i : I, W i) where
  carrier := {v | {i : I | v i ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' {u v} hu hv := (hu.union hv).subset fun i hi ↦ by
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hu0 : u i = 0 := not_not.mp hnot.1
    have hv0 : v i = 0 := not_not.mp hnot.2
    exact hi (by simp [hu0, hv0])
  smul_mem' c {v} hv := hv.subset fun i hi ↦ fun hv0 ↦ hi (by simp [hv0])

/-- Membership characterization for `piFiniteSupportSubmodule`. -/
@[simp]
theorem mem_piFiniteSupportSubmodule {k : Type u} [Field k] {I : Type*} {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] {v : ∀ i : I, W i} :
    v ∈ piFiniteSupportSubmodule k W ↔ {i : I | v i ≠ 0}.Finite :=
  Iff.rfl

/-- Canonical inclusion of the `i`-th coordinate into `piFiniteSupportSubmodule k W`. -/
@[expose] def piFiniteSupportSingle (k : Type u) [Field k] {I : Type*} {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [DecidableEq I] (i : I) :
    W i →ₗ[k] piFiniteSupportSubmodule k W where
  toFun x := ⟨Pi.single i x, (Set.finite_singleton i).subset fun m hm ↦ by
    by_contra hne
    exact hm (Pi.single_eq_of_ne hne x)⟩
  map_add' _ _ := Subtype.ext (Pi.single_add i _ _)
  map_smul' _ _ := Subtype.ext (Pi.single_smul i _ _)

/-- Evaluation of `piFiniteSupportSingle` at any coordinate. -/
@[simp]
theorem piFiniteSupportSingle_apply {k : Type u} [Field k] {I : Type*} {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [DecidableEq I] (i : I) (x : W i) :
    (piFiniteSupportSingle k i x).1 = Pi.single i x :=
  rfl

variable {k : Type u} {K I : Type*} [Field k] [Monoid K]

/-- Coordinatewise `K`-representation on a product `∀ i : I, W i`. -/
@[expose] def piRepresentation {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (ρ : ∀ i : I, Representation k K (W i)) :
    Representation k K (∀ i : I, W i) where
  toFun g :=
    { toFun := fun v i ↦ ρ i g (v i)
      map_add' := fun _ _ ↦ funext fun i ↦ map_add (ρ i g) _ _
      map_smul' := fun _ _ ↦ funext fun i ↦ map_smul (ρ i g) _ _ }
  map_one' := LinearMap.ext fun _ ↦ funext fun i ↦ by simp
  map_mul' g₁ g₂ := LinearMap.ext fun _ ↦ funext fun i ↦ by simp [map_mul]

@[simp]
theorem piRepresentation_apply {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (ρ : ∀ i : I, Representation k K (W i)) (g : K) (v : ∀ i : I, W i) (i : I) :
    piRepresentation ρ g v i = ρ i g (v i) :=
  rfl

private lemma nontrivial_of_isIrreducible {U : Type*} [AddCommGroup U] [Module k U]
    {σ : Representation k K U} [σ.IsIrreducible] : Nontrivial U := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hbt : (⊥ : Subrepresentation σ) = ⊤ :=
    Subrepresentation.toSubmodule_injective (Submodule.ext fun u ↦ by
      simp [Subsingleton.elim u 0])
  exact bot_ne_top hbt

private lemma intertwiningMap_eq_zero_of_isEmpty_equiv {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]
    {σ₁ : Representation k K U₁} {σ₂ : Representation k K U₂}
    [σ₁.IsIrreducible] [σ₂.IsIrreducible]
    (h : IsEmpty (Representation.Equiv σ₁ σ₂)) (f : Representation.IntertwiningMap σ₁ σ₂) :
    f = 0 := by
  by_contra hne
  have hinj : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hne
  have hne_bot : f.range ≠ ⊥ := fun hbot ↦
    hne ((Representation.IntertwiningMap.eq_zero_iff_range_eq_bot f).mpr hbot)
  have hsurj : Function.Surjective f :=
    (Representation.IntertwiningMap.surjective_iff_range_eq_top f).mpr
      ((eq_bot_or_eq_top f.range).resolve_left hne_bot)
  exact h.false (Representation.IntertwiningMap.ofBijective f ⟨hinj, hsurj⟩)

private lemma exists_intertwiner_ne_zero_of_isotypic [IsAlgClosed k] {U W : Type*}
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {σ : Representation k K U} [σ.IsIrreducible]
    {ρ : Representation k K W} (hiso : kTypeIsotypicSubmodule ρ σ = ⊤) {x : W} (hx : x ≠ 0) :
    ∃ ψ : Representation.IntertwiningMap ρ σ, ψ x ≠ 0 := by
  classical
  have _ : FiniteDimensional k (Representation.IntertwiningMap σ ρ) := by
    let ι : Representation.IntertwiningMap σ ρ →ₗ[k] (U →ₗ[k] W) :=
      { toFun := Representation.IntertwiningMap.toLinearMap
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.of_injective ι (Representation.IntertwiningMap.toLinearMap_injective σ ρ)
  let b := Module.finBasis k (Representation.IntertwiningMap σ ρ)
  let r := Module.finrank k (Representation.IntertwiningMap σ ρ)
  let Φ : (Fin r → U) →ₗ[k] W :=
    { toFun := fun u ↦ ∑ j : Fin r, b j (u j)
      map_add' := fun _ _ ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [map_smul, Finset.smul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    funext j
    exact fin_intertwiner_sum_eq_zero_imp r b b.linearIndependent u hu j
  have hΦ_surj : Function.Surjective Φ := by
    intro w
    have hw : w ∈ kTypeIsotypicSubmodule ρ σ := hiso ▸ Submodule.mem_top
    have hle : kTypeIsotypicSubmodule ρ σ ≤ LinearMap.range Φ := by
      refine iSup_le fun f ↦ ?_
      rintro _ ⟨u, rfl⟩
      refine ⟨fun j ↦ b.repr f j • u, ?_⟩
      change ∑ j : Fin r, b j (b.repr f j • u) = f u
      calc ∑ j : Fin r, b j (b.repr f j • u)
          = ∑ j : Fin r, (b.repr f j • b j) u :=
              Finset.sum_congr rfl fun j _ ↦ map_smul (b j) _ u
        _ = (∑ j : Fin r, b.repr f j • b j) u := by rw [Representation.IntertwiningMap.sum_apply]
        _ = f u := by rw [b.sum_repr f]
    exact hle hw
  let eΦ : (Fin r → U) ≃ₗ[k] W := LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  have hne : eΦ.symm x ≠ 0 := fun h0 ↦ hx (by simpa using congrArg eΦ h0)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin r, eΦ.symm x j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  refine ⟨{ toLinearMap := (LinearMap.proj j₀).comp eΦ.symm.toLinearMap
            isIntertwining' := fun g ↦ LinearMap.ext fun w ↦ ?_ }, hj₀⟩
  have hEq : eΦ.symm (ρ g w) = fun j ↦ σ g (eΦ.symm w j) := by
    apply eΦ.injective
    rw [eΦ.apply_symm_apply]
    change ρ g w = ∑ j : Fin r, b j (σ g (eΦ.symm w j))
    conv_lhs => rw [← eΦ.apply_symm_apply w]
    change ρ g (∑ j : Fin r, b j (eΦ.symm w j)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ ((b j).isIntertwining _ _ g _).symm
  exact congrArg (fun u : Fin r → U ↦ u j₀) hEq

private lemma surjective_pi_fin_of_pairwise_inequiv {E : Type*} [AddCommGroup E] [Module k E]
    {τ : Representation k K E} {U : I → Type w} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
    {σ : ∀ i : I, Representation k K (U i)} [∀ i, (σ i).IsIrreducible]
    (hineq : Pairwise fun i j ↦ IsEmpty (Representation.Equiv (σ i) (σ j))) :
    ∀ (n : ℕ) (idx : Fin n → I), Function.Injective idx →
      ∀ (q : ∀ j : Fin n, Representation.IntertwiningMap τ (σ (idx j))),
        (∀ j, Function.Surjective (q j)) →
        Function.Surjective (fun e : E ↦ fun j : Fin n ↦ q j e)
  | 0, _, _, _, _ => fun _ ↦ ⟨0, funext fun j ↦ Fin.elim0 j⟩
  | n + 1, idx, hidx, q, hq => by
      let idx' : Fin n → I := fun j ↦ idx j.castSucc
      have hidx' : Function.Injective idx' := hidx.comp (Fin.castSucc_injective n)
      let q' : ∀ j : Fin n, Representation.IntertwiningMap τ (σ (idx' j)) :=
        fun j ↦ q j.castSucc
      have hsurj' := surjective_pi_fin_of_pairwise_inequiv hineq n idx' hidx' q'
        (fun j ↦ hq j.castSucc)
      let ker' : Submodule k E := ⨅ j : Fin n, LinearMap.ker (q' j).toLinearMap
      let imgLast : Subrepresentation (σ (idx (Fin.last n))) :=
        { toSubmodule := Submodule.map (q (Fin.last n)).toLinearMap ker'
          apply_mem_toSubmodule := fun g _ ⟨e, he, hqe⟩ ↦ by
            rw [← hqe]
            refine ⟨τ g e, ?_, (q (Fin.last n)).isIntertwining _ _ g e⟩
            change τ g e ∈ ⨅ j : Fin n, LinearMap.ker (q' j).toLinearMap
            change e ∈ ⨅ j : Fin n, LinearMap.ker (q' j).toLinearMap at he
            rw [Submodule.mem_iInf] at he ⊢
            intro j
            rw [LinearMap.mem_ker]
            change q' j (τ g e) = 0
            rw [(q' j).isIntertwining _ _ g e]
            have h0 : q' j e = 0 := (LinearMap.mem_ker.mp (he j))
            rw [h0, map_zero] }
      rcases eq_bot_or_eq_top imgLast with hbot | htop
      · exfalso
        have hker_le : ker' ≤ LinearMap.ker (q (Fin.last n)).toLinearMap := by
          intro e he
          have hmem : q (Fin.last n) e ∈ imgLast.toSubmodule := ⟨e, he, rfl⟩
          rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
          exact hmem
        have _ : Nontrivial (U (idx (Fin.last n))) :=
          nontrivial_of_isIrreducible (σ := σ (idx (Fin.last n)))
        obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U (idx (Fin.last n)))
        obtain ⟨e₀, he₀⟩ := hq (Fin.last n) u₀
        have hfac : ∀ j : Fin n, ∀ u : U (idx' j), ∃ e : E,
            (∀ m : Fin n, q' m e = if h : m = j then h ▸ u else 0) := fun j u ↦ by
          classical
          obtain ⟨e, he⟩ := hsurj' (fun m : Fin n ↦ if h : m = j then h ▸ u else 0)
          exact ⟨e, fun m ↦ congrFun he m⟩
        have hzero_on_j : ∀ j : Fin n, ∀ u : U (idx' j), ∀ e : E,
            (∀ m : Fin n, q' m e = if h : m = j then h ▸ u else 0) →
            q (Fin.last n) e = 0 := fun j u e he ↦ by
          classical
          let ψ : Representation.IntertwiningMap (σ (idx' j)) (σ (idx (Fin.last n))) :=
            { toLinearMap :=
                { toFun := fun x ↦ q (Fin.last n) (hfac j x).choose
                  map_add' := fun x₁ x₂ ↦ by
                    rw [← map_add, ← sub_eq_zero, ← map_sub]
                    refine hker_le ((Submodule.mem_iInf _).mpr fun m ↦ ?_)
                    rw [LinearMap.mem_ker]
                    change q' m _ = 0
                    rw [map_sub, map_add, (hfac j (x₁ + x₂)).choose_spec m,
                      (hfac j x₁).choose_spec m, (hfac j x₂).choose_spec m]
                    split_ifs with h
                    · subst h; simp
                    · simp
                  map_smul' := fun c x ↦ by
                    rw [← map_smul, ← sub_eq_zero, ← map_sub]
                    refine hker_le ((Submodule.mem_iInf _).mpr fun m ↦ ?_)
                    rw [LinearMap.mem_ker]
                    change q' m _ = 0
                    rw [map_sub, map_smul, (hfac j (c • x)).choose_spec m,
                      (hfac j x).choose_spec m]
                    split_ifs with h
                    · subst h; simp
                    · simp }
              isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
                change q (Fin.last n) (hfac j (σ (idx' j) g x)).choose =
                  σ (idx (Fin.last n)) g (q (Fin.last n) (hfac j x).choose)
                rw [← (q (Fin.last n)).isIntertwining _ _ g _, ← sub_eq_zero, ← map_sub]
                refine hker_le ((Submodule.mem_iInf _).mpr fun m ↦ ?_)
                rw [LinearMap.mem_ker]
                change q' m _ = 0
                rw [map_sub, (q' m).isIntertwining _ _ g _,
                  (hfac j (σ (idx' j) g x)).choose_spec m, (hfac j x).choose_spec m]
                split_ifs with h
                · subst h; simp
                · simp }
          have hψ0 : ψ = 0 := intertwiningMap_eq_zero_of_isEmpty_equiv
            (hineq (hidx.ne (Fin.castSucc_lt_last j).ne)) ψ
          have hdiff : e - (hfac j u).choose ∈ ker' := (Submodule.mem_iInf _).mpr fun m ↦ by
            rw [LinearMap.mem_ker]
            change q' m (e - (hfac j u).choose) = 0
            rw [map_sub, he m, (hfac j u).choose_spec m, sub_self]
          have h1 : q (Fin.last n) e - q (Fin.last n) (hfac j u).choose = 0 := by
            rw [← map_sub]; exact hker_le hdiff
          have h2 : q (Fin.last n) (hfac j u).choose = 0 :=
            congrArg (fun φ : Representation.IntertwiningMap _ _ ↦ φ u) hψ0
          rwa [h2, sub_zero] at h1
        let eSum : E := ∑ j : Fin n, (hfac j (q' j e₀)).choose
        have hdiff0 : e₀ - eSum ∈ ker' := (Submodule.mem_iInf _).mpr fun m ↦ by
          rw [LinearMap.mem_ker]
          change q' m (e₀ - eSum) = 0
          rw [map_sub, map_sum]
          have hsum_m : ∑ j : Fin n, q' m (hfac j (q' j e₀)).choose = q' m e₀ := by
            rw [Finset.sum_eq_single m (fun j _ hjm ↦ by
              rw [(hfac j (q' j e₀)).choose_spec m]
              split_ifs with h
              · exact (hjm h.symm).elim
              · rfl)
              (fun h ↦ (h (Finset.mem_univ m)).elim)]
            simp [(hfac m (q' m e₀)).choose_spec m]
          rw [hsum_m, sub_self]
        have heSum0 : q (Fin.last n) eSum = 0 := by
          rw [map_sum]
          exact Finset.sum_eq_zero fun j _ ↦
            hzero_on_j j (q' j e₀) _ (hfac j (q' j e₀)).choose_spec
        have h0 : q (Fin.last n) e₀ = 0 := by
          have h := hker_le hdiff0
          rw [LinearMap.mem_ker] at h
          change q (Fin.last n) (e₀ - eSum) = 0 at h
          rwa [map_sub, heSum0, sub_zero] at h
        exact hu₀ (he₀.symm.trans h0)
      · intro y
        obtain ⟨e₁, he₁⟩ := hsurj' (fun j : Fin n ↦ y j.castSucc)
        have hmem : y (Fin.last n) - q (Fin.last n) e₁ ∈ imgLast.toSubmodule := by
          rw [htop]; trivial
        obtain ⟨e₂, he₂_ker, he₂_eq⟩ := hmem
        refine ⟨e₁ + e₂, funext fun j ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · change (q (Fin.last n)).toLinearMap (e₁ + e₂) = y (Fin.last n)
          rw [map_add, he₂_eq]
          exact add_sub_cancel _ _
        · have h0 : q' j' e₂ = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp he₂_ker j')
          change q' j' (e₁ + e₂) = y j'.castSucc
          rw [map_add, h0, add_zero]
          exact congrFun he₁ j'

/-- **Exact Characterization of `K`-Finite Vectors in Admissible Isotypic Products**: in a product
`∀ i : I, W i` of finite-dimensional `σ i`-isotypic blocks for pairwise inequivalent
finite-dimensional irreducible `K`-types `σ i` over an algebraically closed field `k`, a vector is
`K`-finite if and only if it has finite support. -/
theorem mem_kFiniteSubmodule_pi_iff_finite_support [IsAlgClosed k] {W : I → Type*} {U : I → Type w}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, FiniteDimensional k (W i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)] [∀ i, FiniteDimensional k (U i)]
    (ρ : ∀ i : I, Representation k K (W i))
    (σ : ∀ i : I, Representation k K (U i)) [∀ i, (σ i).IsIrreducible]
    (hineq : Pairwise fun i j ↦ IsEmpty (Representation.Equiv (σ i) (σ j)))
    (hiso : ∀ i : I, kTypeIsotypicSubmodule (ρ i) (σ i) = ⊤)
    (v : ∀ i : I, W i) :
    v ∈ (piRepresentation ρ).kFiniteSubmodule ↔ {i : I | v i ≠ 0}.Finite := by
  classical
  constructor
  · intro hv
    let E : Subrepresentation (piRepresentation ρ) :=
      { toSubmodule := Submodule.span k (Set.range fun g : K ↦ piRepresentation ρ g v)
        apply_mem_toSubmodule := fun g _ hw ↦ by
          induction hw using Submodule.span_induction with
          | mem _ h =>
            obtain ⟨h', rfl⟩ := h
            exact Submodule.subset_span ⟨g * h', by simp [map_mul]⟩
          | zero => simp
          | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
          | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha }
    have _ : FiniteDimensional k E.toSubmodule :=
      (Representation.mem_kFiniteSubmodule (piRepresentation ρ)).mp hv
    have hvE : v ∈ E.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
    let d := Module.finrank k E.toSubmodule
    by_contra hinf
    obtain ⟨S, hS_sub, hS_card⟩ := (Set.Infinite.exists_subset_card_eq hinf (d + 1))
    let eqv : Fin (d + 1) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS_card)).symm
    let idx : Fin (d + 1) → I := fun j ↦ (eqv j).1
    have hidx : Function.Injective idx := Subtype.val_injective.comp eqv.injective
    have hex_q : ∀ j : Fin (d + 1), ∃ q : Representation.IntertwiningMap E.toRepresentation
        (σ (idx j)), Function.Surjective q := fun j ↦ by
      have hvj : v (idx j) ≠ 0 := hS_sub (eqv j).2
      obtain ⟨ψ, hψ⟩ := exists_intertwiner_ne_zero_of_isotypic (hiso (idx j)) hvj
      let proj : Representation.IntertwiningMap E.toRepresentation (ρ (idx j)) :=
        { toLinearMap := (LinearMap.proj (idx j)).comp E.toSubmodule.subtype
          isIntertwining' := fun _ ↦ rfl }
      let q : Representation.IntertwiningMap E.toRepresentation (σ (idx j)) := ψ.comp proj
      have hq_val : q ⟨v, hvE⟩ = ψ (v (idx j)) := rfl
      have hq_ne : q ≠ 0 := fun h0 ↦ hψ <| by
        rw [← hq_val]
        exact congrArg (fun f : Representation.IntertwiningMap _ _ ↦ f ⟨v, hvE⟩) h0
      have hne_bot : q.range ≠ ⊥ := fun hbot ↦
        hq_ne ((Representation.IntertwiningMap.eq_zero_iff_range_eq_bot q).mpr hbot)
      exact ⟨q, (Representation.IntertwiningMap.surjective_iff_range_eq_top q).mpr
        ((eq_bot_or_eq_top q.range).resolve_left hne_bot)⟩
    choose q hq using hex_q
    let Q : E.toSubmodule →ₗ[k] (∀ j : Fin (d + 1), U (idx j)) :=
      { toFun := fun e j ↦ q j e
        map_add' := fun _ _ ↦ funext fun j ↦ map_add (q j) _ _
        map_smul' := fun _ _ ↦ funext fun j ↦ map_smul (q j) _ _ }
    have hQ_surj : Function.Surjective Q :=
      surjective_pi_fin_of_pairwise_inequiv hineq (d + 1) idx hidx q hq
    have hle : Module.finrank k (∀ j : Fin (d + 1), U (idx j)) ≤ d :=
      LinearMap.finrank_le_finrank_of_surjective hQ_surj
    have hpos : ∀ j : Fin (d + 1), 1 ≤ Module.finrank k (U (idx j)) := fun j ↦ by
      have _ : Nontrivial (U (idx j)) := nontrivial_of_isIrreducible (σ := σ (idx j))
      exact Module.finrank_pos
    have hsum_ge : d + 1 ≤ Module.finrank k (∀ j : Fin (d + 1), U (idx j)) := by
      rw [Module.finrank_pi_fintype]
      calc d + 1 = ∑ _j : Fin (d + 1), 1 := by simp
        _ ≤ ∑ j : Fin (d + 1), Module.finrank k (U (idx j)) :=
            Finset.sum_le_sum fun j _ ↦ hpos j
    omega
  · intro hfin
    let s : Finset I := hfin.toFinset
    let Φ : (∀ i : s, W i.1) →ₗ[k] (∀ i : I, W i) :=
      { toFun := fun u i ↦ if hi : i ∈ s then u ⟨i, hi⟩ else 0
        map_add' := fun _ _ ↦ funext fun i ↦ by
          dsimp
          split_ifs <;> simp
        map_smul' := fun _ _ ↦ funext fun i ↦ by
          dsimp
          split_ifs <;> simp }
    have hle : Submodule.span k (Set.range fun g : K ↦ piRepresentation ρ g v) ≤
        LinearMap.range Φ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, rfl⟩
      refine ⟨fun i ↦ ρ i.1 g (v i.1), funext fun i ↦ ?_⟩
      change (if hi : i ∈ s then ρ i g (v i) else 0) = ρ i g (v i)
      split_ifs with hi
      · rfl
      · have hv0 : v i = 0 := by
          by_contra hne
          exact hi (hfin.mem_toFinset.mpr hne)
        simp [hv0]
    rw [Representation.mem_kFiniteSubmodule]
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- **Schur Block-Diagonality on Admissible `K`-Isotypic Direct Sums**: every purely algebraic
`K`-intertwiner `f` between the finitely supported direct sums of two `K`-isotypic products
preserves each isotypic coordinate `i : I`:
`(f w).1 i = (f (piFiniteSupportSingle k i (w.1 i))).1 i`. -/
theorem pi_intertwiner_apply_coord_eq {W₁ W₂ : I → Type*} {U : I → Type w}
    [DecidableEq I]
    [∀ i, AddCommGroup (W₁ i)] [∀ i, Module k (W₁ i)]
    [∀ i, AddCommGroup (W₂ i)] [∀ i, Module k (W₂ i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
    (ρ₁ : ∀ i : I, Representation k K (W₁ i))
    (ρ₂ : ∀ i : I, Representation k K (W₂ i))
    (σ : ∀ i : I, Representation k K (U i)) [∀ i, (σ i).IsIrreducible]
    (hineq : Pairwise fun i j ↦ IsEmpty (Representation.Equiv (σ i) (σ j)))
    (hiso₁ : ∀ i : I, kTypeIsotypicSubmodule (ρ₁ i) (σ i) = ⊤)
    (hiso₂ : ∀ i : I, kTypeIsotypicSubmodule (ρ₂ i) (σ i) = ⊤)
    (f : piFiniteSupportSubmodule k W₁ →ₗ[k] piFiniteSupportSubmodule k W₂)
    (hfK : ∀ (g : K) (w : piFiniteSupportSubmodule k W₁) (i : I),
      (f ⟨piRepresentation ρ₁ g w.1, w.2.subset fun j hj ↦ fun h0 ↦ hj (by simp [h0])⟩).1 i =
        ρ₂ i g ((f w).1 i))
    (w : piFiniteSupportSubmodule k W₁) (i : I) :
    (f w).1 i = (f (piFiniteSupportSingle k i (w.1 i))).1 i := by
  let π₁_fin : Representation k K (piFiniteSupportSubmodule k W₁) :=
    { toFun := fun g ↦ (piRepresentation ρ₁ g).restrict fun u hu ↦
        hu.subset fun j hj ↦ fun h0 ↦ hj (by simp [h0])
      map_one' := LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ by
        change ρ₁ _ 1 _ = _; simp)
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ by
        change ρ₁ _ (g₁ * g₂) _ = ρ₁ _ g₁ (ρ₁ _ g₂ _); simp [map_mul]) }
  let π₂_fin : Representation k K (piFiniteSupportSubmodule k W₂) :=
    { toFun := fun g ↦ (piRepresentation ρ₂ g).restrict fun u hu ↦
        hu.subset fun j hj ↦ fun h0 ↦ hj (by simp [h0])
      map_one' := LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ by
        change ρ₂ _ 1 _ = _; simp)
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun _ ↦ Subtype.ext (funext fun _ ↦ by
        change ρ₂ _ (g₁ * g₂) _ = ρ₂ _ g₁ (ρ₂ _ g₂ _); simp [map_mul]) }
  let fInt : Representation.IntertwiningMap π₁_fin π₂_fin :=
    { toLinearMap := f
      isIntertwining' := fun g ↦ LinearMap.ext fun u ↦ Subtype.ext (funext fun j ↦ hfK g u j) }
  have hoff : ∀ j : I, j ≠ i → ∀ x : W₁ j, (f (piFiniteSupportSingle k j x)).1 i = 0 :=
      fun j hji x ↦ by
    let ιj : Representation.IntertwiningMap (ρ₁ j) π₁_fin :=
      { toLinearMap := piFiniteSupportSingle k j
        isIntertwining' := fun g ↦ LinearMap.ext fun y ↦ Subtype.ext <| funext fun m ↦ by
          change Pi.single j (ρ₁ j g y) m = ρ₁ m g (Pi.single j y m)
          by_cases hm : m = j
          · subst hm; simp
          · simp [Pi.single_eq_of_ne hm] }
    let pi_i : Representation.IntertwiningMap π₂_fin (ρ₂ i) :=
      { toLinearMap := (LinearMap.proj i).comp (piFiniteSupportSubmodule k W₂).subtype
        isIntertwining' := fun _ ↦ rfl }
    have hx_mem : x ∈ kTypeIsotypicSubmodule (ρ₁ j) (σ j) := hiso₁ j ▸ Submodule.mem_top
    have himg : (f (piFiniteSupportSingle k j x)).1 i ∈ kTypeIsotypicSubmodule (ρ₂ i) (σ j) :=
      map_mem_kTypeIsotypicSubmodule (pi_i.comp (fInt.comp ιj)) (σ j) hx_mem
    have hindep := iSupIndep_kTypeIsotypicSubmodule (ρ₂ i) σ hineq
    have hdisj : Disjoint (kTypeIsotypicSubmodule (ρ₂ i) (σ j))
        (kTypeIsotypicSubmodule (ρ₂ i) (σ i)) :=
      (hindep j).mono_right (le_iSup₂ (f := fun m (_ : m ≠ j) ↦
        kTypeIsotypicSubmodule (ρ₂ i) (σ m)) i hji.symm)
    rw [hiso₂ i, disjoint_top] at hdisj
    rw [hdisj, Submodule.mem_bot] at himg
    exact himg
  let s : Finset I := w.2.toFinset
  have hw_eq : w = ∑ j ∈ s, piFiniteSupportSingle k j (w.1 j) := by
    apply Subtype.ext
    funext m
    rw [Submodule.coe_sum, Finset.sum_apply]
    by_cases hm : m ∈ s
    · rw [Finset.sum_eq_single m
        (fun j _ hjm ↦ Pi.single_eq_of_ne (Ne.symm hjm) _)
        (fun h ↦ (h hm).elim)]
      simp
    · have hw0 : w.1 m = 0 := by
        by_contra hne
        exact hm (w.2.mem_toFinset.mpr hne)
      rw [hw0]
      exact (Finset.sum_eq_zero fun j hj ↦
        Pi.single_eq_of_ne (fun h ↦ hm (by rwa [h])) _).symm
  by_cases hi : i ∈ s
  · conv_lhs => rw [hw_eq]
    rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_single i
      (fun j _ hji ↦ hoff j hji (w.1 j)) (fun h ↦ (h hi).elim)
  · have hwi0 : w.1 i = 0 := by
      by_contra hne
      exact hi (w.2.mem_toFinset.mpr hne)
    have hsingle0 : piFiniteSupportSingle k i (w.1 i) = 0 := by
      rw [hwi0, map_zero]
    rw [hsingle0, map_zero, Submodule.coe_zero, Pi.zero_apply]
    conv_lhs => rw [hw_eq]
    rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j hj ↦ hoff j (fun h ↦ hi (by rwa [← h])) (w.1 j)

end IsotypicProducts

end PaperLib.RepresentationTheory.Reductive.CasselmanWallach
