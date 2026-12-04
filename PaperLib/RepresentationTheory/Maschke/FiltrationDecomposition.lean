/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.FreeModule.Filtration
public import PaperLib.RepresentationTheory.Character.Filtration

import TauCeti.RepresentationTheory.AsModule

/-!
# Filtration Splitting over Semisimple Rings and Regular Embeddings of Simple Modules

Over a semisimple ring (and in particular over a finite group algebra $\mathbf{k}[G]$ when
$|G|$ is invertible in the field $\mathbf{k}$), every submodule is complemented and every finite
filtration $0 = W_0 \le W_1 \le \dots \le W_n = M$ splits as a direct sum of its successive
subquotients $W_{i+1} / W_i$. Independently of characteristic, over any field $\mathbf{k}$ and
finite group $G$, every simple $\mathbf{k}[G]$-module (equivalently, every irreducible
$G$-representation) embeds into the left regular module $\mathbf{k}[G]$ via
$v \mapsto \sum_{g \in G} f(g v) g^{-1}$ for any nonzero $\mathbf{k}$-linear functional $f$.
All declarations compile `sorry`-free under standard Lean axioms.

## Main definitions

* `Representation.directSumAsModuleEquiv`: canonical $\mathbf{k}[G]$-linear equivalence between
  $(\bigoplus_i \rho_i).\mathrm{asModule}$ and $\bigoplus_i \rho_i.\mathrm{asModule}$.
* `MonoidAlgebra.regularEmbeddingOfLinearForm`: explicit $\mathbf{k}[G]$-linear map
  $v \mapsto \sum_{g \in G} f(g v) g^{-1}$ from a $\mathbf{k}[G]$-module into the left regular
  module $\mathbf{k}[G]$.
* `Representation.regularIntertwiningOfLinearForm`: explicit intertwining map
  $v \mapsto \sum_{g \in G} f(\rho(g) v) g^{-1}$ from a representation $\rho$ into
  `Representation.leftRegular k G`.

## Main results

* `IsSemisimpleModule.nonempty_filtrationGraded_linearEquiv`: splitting of any well-ordered
  exhaustive filtration of a semisimple module into the direct sum of its associated graded pieces.
* `IsSemisimpleModule.nonempty_filtrationEquivDirectSum`: splitting of any finite filtration
  $0 = W_0 \le \dots \le W_n = M$ of a semisimple module into $\bigoplus_{i < n} W_{i+1} / W_i$.
* `MonoidAlgebra.nonempty_filtrationEquivDirectSum`: Maschke-type filtration splitting for modules
  over $\mathbf{k}[G]$ when $\mathbf{k}$ is a field and $|G| \in \mathbf{k}^\times$.
* `Representation.nonempty_filtrationEquivDirectSum` and
  `Representation.nonempty_filtrationEquivDirectSum_of_isUnit_card`: splitting of a finite
  subrepresentation filtration into the direct sum of its subquotient representations.
* `MonoidAlgebra.span_single_smul_eq_top_of_isSimpleModule` and
  `Representation.span_apply_eq_top_of_isIrreducible`: cyclic generation over $\mathbf{k}$ of any
  simple $\mathbf{k}[G]$-module or irreducible $G$-representation by the $G$-orbit of any nonzero
  vector.
* `MonoidAlgebra.regularEmbeddingOfLinearForm_injective` and
  `Representation.regularIntertwiningOfLinearForm_injective`: injectivity of the regular
  embedding whenever the module or representation is simple/irreducible and $f \ne 0$.
* `MonoidAlgebra.exists_injective_linearMap_regular_of_isSimpleModule`,
  `MonoidAlgebra.exists_linearEquiv_submodule_regular_of_isSimpleModule`,
  `Representation.exists_injective_intertwiningMap_leftRegular_of_isIrreducible`, and
  `Representation.exists_equiv_subrepresentation_leftRegular_of_isIrreducible`: every simple
  $\mathbf{k}[G]$-module (or irreducible $G$-representation) over an arbitrary field $\mathbf{k}$
  is isomorphic to a submodule (or subrepresentation) of the left regular representation.

## References

* Jean-Pierre Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics,
  vol. 42, Springer-Verlag, 1977, DOI `10.1007/978-1-4684-9458-7`.
* Charles W. Curtis and Irving Reiner, *Methods of Representation Theory, with Applications to
  Finite Groups and Orders, Vol. I*, John Wiley & Sons, 1981, ISBN `0471189944`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, vol. 189,
  Springer, 1999, DOI `10.1007/978-1-4612-0525-8`.

## Tags

Maschke's theorem, semisimple module, filtration, regular representation, irreducible representation
-/

public section

open scoped DirectSum MonoidAlgebra

/-! ### Filtration Splitting over Semisimple Modules and Group Algebras -/

namespace IsSemisimpleModule

section WellOrdered

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] [IsSemisimpleModule R M]
  [LinearOrder ι] [WellFoundedLT ι]

/-- Any well-ordered exhaustive filtration `F : ι → Submodule R M` of a semisimple module `M`
splits `R`-linearly as the direct sum of its associated graded pieces
`Submodule.filtrationGraded F i`. -/
theorem nonempty_filtrationGraded_linearEquiv
    (F : ι → Submodule R M) (htop : ⨆ i, F i = ⊤) :
    Nonempty ((⨁ i, Submodule.filtrationGraded F i) ≃ₗ[R] M) := by
  have hsec : ∀ i, ∃ s : Submodule.filtrationGraded F i →ₗ[R] F i,
      Submodule.filtrationGradedMkQ F i ∘ₗ s = LinearMap.id := fun i ↦
    IsSemisimpleModule.lifting_property (Submodule.filtrationGradedMkQ F i)
      (Submodule.filtrationGradedMkQ_surjective F i) LinearMap.id
  choose σ hσ using hsec
  exact ⟨Submodule.filtrationDirectSumEquiv F htop σ hσ⟩

end WellOrdered

section FiniteFiltration

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [IsSemisimpleModule R M]

/-- Any finite filtration $0 = W_0 \le W_1 \le \dots \le W_n = M$ of a semisimple $R$-module $M$
splits $R$-linearly as the direct sum of its successive subquotients $W_{i+1} / W_i$. -/
theorem nonempty_filtrationEquivDirectSum {n : ℕ}
    (W : Fin (n + 1) → Submodule R M) (hW : Monotone W) (h0 : W 0 = ⊥) (hn : W (Fin.last n) = ⊤) :
    Nonempty (M ≃ₗ[R] (⨁ i : Fin n, ↥(W i.succ) ⧸ (W i.castSucc).submoduleOf (W i.succ))) := by
  let F : Fin n → Submodule R M := fun i ↦ W i.succ
  have hpred : ∀ i : Fin n, Submodule.filtrationPred F i = W i.castSucc := by
    intro i
    apply le_antisymm
    · exact iSup₂_le fun j hj ↦ hW (Nat.succ_le_iff.mpr hj)
    · rcases i with ⟨_ | m, hm⟩
      · change W 0 ≤ Submodule.filtrationPred F ⟨0, hm⟩
        rw [h0]
        exact bot_le
      · let j : Fin n := ⟨m, Nat.lt_of_succ_lt hm⟩
        have hj : j < ⟨m + 1, hm⟩ := Nat.lt_succ_self m
        have hEq : (⟨m + 1, hm⟩ : Fin n).castSucc = j.succ := rfl
        rw [hEq]
        exact Submodule.le_filtrationPred_of_lt (F := F) hj
  have htop : ⨆ i : Fin n, F i = ⊤ := by
    rcases n with _ | m
    · have hbot : (⊥ : Submodule R M) = ⊤ := by
        rw [← h0, ← hn]
        rfl
      rw [eq_top_iff, ← hbot]
      exact bot_le
    · rw [eq_top_iff, ← hn]
      exact le_iSup F (Fin.last m)
  obtain ⟨e⟩ := nonempty_filtrationGraded_linearEquiv F htop
  refine ⟨e.symm.trans (DirectSum.congrLinearEquiv fun i ↦ ?_)⟩
  exact Submodule.quotEquivOfEq _ _ (by rw [hpred i])

end FiniteFiltration

end IsSemisimpleModule

namespace MonoidAlgebra

section MaschkeFiltration

/-- Under Maschke's hypothesis (`IsUnit (Nat.card G : k)` over a field `k`, which automatically
forces `G` to be finite), any finite filtration $0 = W_0 \le W_1 \le \dots \le W_n = V$ of a
$\mathbf{k}[G]$-module splits $\mathbf{k}[G]$-linearly into the direct sum of its successive
subquotients. -/
theorem nonempty_filtrationEquivDirectSum {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k[G] V] (hG : IsUnit (Nat.card G : k)) {n : ℕ}
    (W : Fin (n + 1) → Submodule k[G] V) (hW : Monotone W)
    (h0 : W 0 = ⊥) (hn : W (Fin.last n) = ⊤) :
    Nonempty (V ≃ₗ[k[G]] (⨁ i : Fin n, ↥(W i.succ) ⧸ (W i.castSucc).submoduleOf (W i.succ))) := by
  have : NeZero (Nat.card G : k) := ⟨hG.ne_zero⟩
  exact IsSemisimpleModule.nonempty_filtrationEquivDirectSum W hW h0 hn

end MaschkeFiltration

end MonoidAlgebra

/-! ### Direct Sum and Filtration Splitting for Group Representations -/

namespace Representation

section DirectSumAsModule

variable {k G ι : Type*} [CommSemiring k] [Monoid G]
  {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]

private theorem congrLinearEquiv_apply_idx
    {R : Type*} [Semiring R] {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (u : ∀ i, M i ≃ₗ[R] N i) (x : ⨁ i, M i) (j : ι) :
    (DirectSum.congrLinearEquiv u x) j = u j (x j) := by
  rw [← LinearEquiv.coe_toLinearMap, DirectSum.congrLinearEquiv_toLinearMap, DirectSum.lmap_apply]
  rfl

private noncomputable def directSumAsModuleLinearEquivK
    (ρ : ∀ i, Representation k G (V i)) :
    (Representation.directSum ρ).asModule ≃ₗ[k] (⨁ i, (ρ i).asModule) :=
  (Representation.directSum ρ).asModuleEquiv.trans
    (DirectSum.congrLinearEquiv fun i ↦ (ρ i).asModuleEquiv.symm)

private theorem directSumAsModuleLinearEquivK_symm_smul
    (ρ : ∀ i, Representation k G (V i)) (r : k[G]) (x : ⨁ i, (ρ i).asModule) :
    (directSumAsModuleLinearEquivK ρ).symm (r • x) =
      r • (directSumAsModuleLinearEquivK ρ).symm x := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ hr₁ hr₂ => simp [add_smul, map_add, hr₁, hr₂]
  | single g c =>
    apply (Representation.directSum ρ).asModuleEquiv.injective
    rw [Representation.single_smul]
    change DirectSum.congrLinearEquiv (fun i ↦ (ρ i).asModuleEquiv)
        (MonoidAlgebra.single g c • x) =
      c • Representation.directSum ρ g
        (DirectSum.congrLinearEquiv (fun i ↦ (ρ i).asModuleEquiv) x)
    ext j
    rw [congrLinearEquiv_apply_idx, DirectSum.smul_apply]
    simp only [Representation.single_smul, Representation.asModuleEquiv_apply]
    rw [DirectSum.smul_apply, Representation.directSum_apply, DirectSum.lmap_apply,
      congrLinearEquiv_apply_idx]
    rfl

/-- Canonical $\mathbf{k}[G]$-linear equivalence between $(\bigoplus_i \rho_i).\mathrm{asModule}$
and $\bigoplus_i \rho_i.\mathrm{asModule}$. -/
noncomputable def directSumAsModuleEquiv
    (ρ : ∀ i, Representation k G (V i)) :
    (Representation.directSum ρ).asModule ≃ₗ[k[G]] (⨁ i, (ρ i).asModule) where
  toAddEquiv := (directSumAsModuleLinearEquivK ρ).toAddEquiv
  map_smul' r x := by
    have h := directSumAsModuleLinearEquivK_symm_smul ρ r (directSumAsModuleLinearEquivK ρ x)
    rw [LinearEquiv.symm_apply_apply] at h
    exact (LinearEquiv.eq_symm_apply (directSumAsModuleLinearEquivK ρ)).mp h.symm

/-- Evaluation of `Representation.directSumAsModuleEquiv` at index `i`. -/
@[simp]
theorem directSumAsModuleEquiv_apply
    (ρ : ∀ i, Representation k G (V i)) (x : (Representation.directSum ρ).asModule) (i : ι) :
    directSumAsModuleEquiv ρ x i =
      (ρ i).asModuleEquiv.symm ((Representation.directSum ρ).asModuleEquiv x i) := by
  change (DirectSum.congrLinearEquiv (fun j ↦ (ρ j).asModuleEquiv.symm)
    ((Representation.directSum ρ).asModuleEquiv x)) i = _
  rw [congrLinearEquiv_apply_idx]

/-- Inverse evaluation of `Representation.directSumAsModuleEquiv` at index `i`. -/
theorem directSumAsModuleEquiv_symm_apply_idx
    (ρ : ∀ i, Representation k G (V i)) (x : ⨁ i, (ρ i).asModule) (i : ι) :
    ((Representation.directSum ρ).asModuleEquiv ((directSumAsModuleEquiv ρ).symm x)) i =
      (ρ i).asModuleEquiv (x i) := by
  change (DirectSum.congrLinearEquiv (fun j ↦ (ρ j).asModuleEquiv) x) i = _
  rw [congrLinearEquiv_apply_idx]

end DirectSumAsModule

section RepFiltration

private noncomputable def subrepresentationAsModuleEquiv
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (U : Subrepresentation ρ) :
    ↥(U.asSubmodule) ≃ₗ[k] ↥(U.toSubmodule) where
  toFun x := ⟨ρ.asModuleEquiv x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨ρ.asModuleEquiv.symm x.1, by
    change ρ.asModuleEquiv (ρ.asModuleEquiv.symm x.1) ∈ U.toSubmodule
    rw [LinearEquiv.apply_symm_apply]
    exact x.2⟩
  left_inv x := Subtype.ext (ρ.asModuleEquiv.symm_apply_apply x.1)
  right_inv x := Subtype.ext (ρ.asModuleEquiv.apply_symm_apply x.1)

private theorem map_submoduleOf_subrepresentationAsModuleEquiv
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) :
    Submodule.map (subrepresentationAsModuleEquiv U₂).toLinearMap
        ((U₁.asSubmodule.submoduleOf U₂.asSubmodule).restrictScalars k) =
      (Subrepresentation.ofLe h).toSubmodule := by
  ext ⟨y, hy⟩
  change (∃ x : ↥(U₂.asSubmodule),
      (x : ρ.asModule) ∈ U₁.asSubmodule ∧ subrepresentationAsModuleEquiv U₂ x = ⟨y, hy⟩) ↔
    (⟨y, hy⟩ : ↥(U₂.toSubmodule)) ∈ Subrepresentation.ofLe h
  rw [Subrepresentation.mem_ofLe]
  constructor
  · rintro ⟨x, hx₁, hxy⟩
    have hxe : ρ.asModuleEquiv x.1 = y := congrArg Subtype.val hxy
    rw [Representation.asModuleEquiv_apply] at hxe
    subst hxe
    exact hx₁
  · intro hy₁
    refine ⟨⟨ρ.asModuleEquiv.symm y, ?_⟩, ?_, ?_⟩
    · change ρ.asModuleEquiv (ρ.asModuleEquiv.symm y) ∈ U₂.toSubmodule
      rw [LinearEquiv.apply_symm_apply]
      exact hy
    · change (ρ.asModuleEquiv.symm y : ρ.asModule) ∈ U₁.asSubmodule
      have hsy : ρ.asModuleEquiv (ρ.asModuleEquiv.symm y) = y :=
        ρ.asModuleEquiv.apply_symm_apply y
      rw [Representation.asModuleEquiv_apply] at hsy
      change (ρ.asModuleEquiv.symm y : V) ∈ U₁.toSubmodule
      rw [hsy]
      exact hy₁
    · exact Subtype.ext (ρ.asModuleEquiv.apply_symm_apply y)

private noncomputable def subquotientAsModuleEquiv
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) :
    (↥(U₂.asSubmodule) ⧸ U₁.asSubmodule.submoduleOf U₂.asSubmodule) ≃ₗ[k[G]]
      (Subrepresentation.subquotient h).asModule :=
  let eU := subrepresentationAsModuleEquiv U₂
  let P : Submodule k ↥(U₂.asSubmodule) :=
    (U₁.asSubmodule.submoduleOf U₂.asSubmodule).restrictScalars k
  let e₀ : (↥(U₂.asSubmodule) ⧸ P) ≃ₗ[k]
      (↥(U₂.toSubmodule) ⧸ (Subrepresentation.ofLe h).toSubmodule) :=
    Submodule.Quotient.equiv P (Subrepresentation.ofLe h).toSubmodule eU
      (map_submoduleOf_subrepresentationAsModuleEquiv h)
  let e₁ : (↥(U₂.asSubmodule) ⧸ U₁.asSubmodule.submoduleOf U₂.asSubmodule) ≃ₗ[k]
      (Subrepresentation.subquotient h).asModule :=
    e₀.trans (Subrepresentation.subquotient h).asModuleEquiv.symm
  { toAddEquiv := e₁.toAddEquiv
    map_smul' := fun r q ↦ by
      induction q using Submodule.Quotient.induction_on with
      | H x =>
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add r₁ r₂ hr₁ hr₂ =>
          rw [add_smul, e₁.toAddEquiv.map_add', hr₁, hr₂]
          simp only [RingHom.id_apply, add_smul]
        | single g c =>
          have hx : eU (MonoidAlgebra.single g c • x) = c • U₂.toRepresentation g (eU x) := by
            apply Subtype.ext
            have hsmul : MonoidAlgebra.single g c • (x : ρ.asModule) =
                c • ρ g (ρ.asModuleEquiv x.1) :=
              Representation.single_smul ρ c g x.1
            change ρ.asModuleEquiv (MonoidAlgebra.single g c • (x : ρ.asModule)) =
              c • ρ g (ρ.asModuleEquiv x.1)
            rw [hsmul]
            exact Representation.asModuleEquiv_apply (c • ρ g (ρ.asModuleEquiv x.1) : ρ.asModule)
          have he0 : ∀ y : ↥(U₂.asSubmodule),
              e₀ (Submodule.Quotient.mk (p := P) y) = Submodule.Quotient.mk (eU y) :=
            fun _ ↦ rfl
          change (Subrepresentation.subquotient h).asModuleEquiv.symm
              (e₀ (Submodule.Quotient.mk (p := P) (MonoidAlgebra.single g c • x))) =
            MonoidAlgebra.single g c •
              (Subrepresentation.subquotient h).asModuleEquiv.symm
                (e₀ (Submodule.Quotient.mk (p := P) x))
          rw [he0, he0, hx, Submodule.Quotient.mk_smul, map_smul, Representation.single_smul,
            LinearEquiv.apply_symm_apply, Subrepresentation.subquotient_apply_mk]
          apply (Subrepresentation.subquotient h).asModuleEquiv.injective
          rw [map_smul, LinearEquiv.apply_symm_apply]
          rfl }

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Any finite filtration $0 = F_0 \le F_1 \le \dots \le F_n = V$ of a semisimple representation
$\rho$ is isomorphic as a $G$-representation to the direct sum of its successive subquotients
$F_{i+1} / F_i$. -/
theorem nonempty_filtrationEquivDirectSum
    (ρ : Representation k G V) [Representation.IsSemisimpleRepresentation ρ] {n : ℕ}
    (F : Fin (n + 1) → Subrepresentation ρ) (hF : Monotone F)
    (h0 : F 0 = ⊥) (hn : F (Fin.last n) = ⊤) :
    Nonempty (ρ.Equiv (Representation.directSum
      fun i : Fin n ↦ Subrepresentation.subquotient (hF i.castSucc_le_succ))) := by
  let W : Fin (n + 1) → Submodule k[G] ρ.asModule := fun j ↦ (F j).asSubmodule
  have hW : Monotone W := fun i j hij ↦ hF hij
  have hW0 : W 0 = ⊥ := by
    change (F 0).asSubmodule = ⊥
    rw [h0]
    rfl
  have hWn : W (Fin.last n) = ⊤ := by
    change (F (Fin.last n)).asSubmodule = ⊤
    rw [hn]
    rfl
  have : IsSemisimpleModule k[G] ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  obtain ⟨e⟩ := IsSemisimpleModule.nonempty_filtrationEquivDirectSum W hW hW0 hWn
  let e' : ρ.asModule ≃ₗ[k[G]]
      (Representation.directSum
        fun i : Fin n ↦ Subrepresentation.subquotient (hF i.castSucc_le_succ)).asModule :=
    (e.trans (DirectSum.congrLinearEquiv fun i ↦
      subquotientAsModuleEquiv (hF i.castSucc_le_succ))).trans
      (Representation.directSumAsModuleEquiv _).symm
  exact ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv e'⟩

/-- Under Maschke's hypothesis (`IsUnit (Nat.card G : k)` over a field `k`, which automatically
forces `G` to be finite), any finite filtration $0 = F_0 \le F_1 \le \dots \le F_n = V$ of a
$G$-representation $\rho$ splits as a direct sum of its successive subquotients
$F_{i+1} / F_i$. -/
theorem nonempty_filtrationEquivDirectSum_of_isUnit_card
    {k' G' V' : Type*} [Field k'] [Group G'] (hG : IsUnit (Nat.card G' : k'))
    [AddCommGroup V'] [Module k' V'] (ρ : Representation k' G' V') {n : ℕ}
    (F : Fin (n + 1) → Subrepresentation ρ) (hF : Monotone F)
    (h0 : F 0 = ⊥) (hn : F (Fin.last n) = ⊤) :
    Nonempty (ρ.Equiv (Representation.directSum
      fun i : Fin n ↦ Subrepresentation.subquotient (hF i.castSucc_le_succ))) := by
  have : NeZero (Nat.card G' : k') := ⟨hG.ne_zero⟩
  exact nonempty_filtrationEquivDirectSum ρ F hF h0 hn

end RepFiltration

end Representation

/-! ### Regular Representation Embedding of Simple Modules in Arbitrary Characteristic -/

namespace MonoidAlgebra

private theorem coeff_sum_single_inv {R H : Type*} [Semiring R] [Group H] [Fintype H]
    (c : H → R) (h : H) :
    (∑ u : H, MonoidAlgebra.single u⁻¹ (c u)).coeff h = c h⁻¹ := by
  classical
  rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single h⁻¹]
  · simp
  · intro u _ hu
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    intro hinv
    exact absurd (inv_injective (hinv.trans (inv_inv h).symm)) hu
  · intro hh
    exact absurd (Finset.mem_univ h⁻¹) hh

section SimpleOrbitAndEmbedding

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [Module k[G] V]

/-- In any simple $\mathbf{k}[G]$-module $V$, the $\mathbf{k}$-span of the $G$-orbit
$\{g v \mid g \in G\}$ of any nonzero vector $v \in V$ equals $V$. -/
theorem span_single_smul_eq_top_of_isSimpleModule [IsScalarTower k k[G] V]
    [IsSimpleModule k[G] V] {v : V} (hv : v ≠ 0) :
    Submodule.span k (Set.range fun g : G ↦ MonoidAlgebra.single g (1 : k) • v) = ⊤ := by
  let S : Submodule k V :=
    Submodule.span k (Set.range fun g : G ↦ MonoidAlgebra.single g (1 : k) • v)
  have hS_inv : ∀ (g : G) (w : V), w ∈ S → MonoidAlgebra.of k G g • w ∈ S := by
    intro g w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨h, rfl⟩
      rw [MonoidAlgebra.of_apply]
      dsimp only
      rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
      exact Submodule.subset_span ⟨g * h, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [smul_add]
      exact S.add_mem hx hy
    | smul c x _ hx =>
      rw [MonoidAlgebra.of_apply]
      have hcomm : MonoidAlgebra.single g (1 : k) • (c • x) =
          c • (MonoidAlgebra.single g (1 : k) • x) := by
        rw [← algebraMap_smul k[G] c x, ← mul_smul, ← Algebra.commutes c _, mul_smul,
          algebraMap_smul]
      rw [hcomm]
      exact S.smul_mem c hx
  let S' : Submodule k[G] V := MonoidAlgebra.submoduleOfSMulMem S hS_inv
  have hvS' : v ∈ S' := by
    change v ∈ S
    have h1 : MonoidAlgebra.single (1 : G) (1 : k) • v = v := by
      rw [← MonoidAlgebra.one_def, one_smul]
    rw [← h1]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hne : S' ≠ ⊥ := fun hbot ↦ hv ((Submodule.mem_bot k[G]).mp (hbot ▸ hvS'))
  have htop : S' = ⊤ := (eq_bot_or_eq_top S').resolve_left hne
  ext x
  refine ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩
  change x ∈ S'
  rw [htop]
  exact Submodule.mem_top

section FintypeGroup

variable [Fintype G]

/-- Given a $\mathbf{k}$-linear functional $f : V \to_{\mathbf{k}} \mathbf{k}$ on a
$\mathbf{k}[G]$-module $V$ ($G$ finite), `regularEmbeddingOfLinearForm f` is the
$\mathbf{k}[G]$-linear map $V \to_{\mathbf{k}[G]} \mathbf{k}[G]$ sending
$v \mapsto \sum_{g \in G} f(g v)\, g^{-1}$. -/
noncomputable def regularEmbeddingOfLinearForm [IsScalarTower k k[G] V] (f : V →ₗ[k] k) :
    V →ₗ[k[G]] MonoidAlgebra k G where
  toFun v := ∑ g : G, MonoidAlgebra.single g⁻¹ (f (MonoidAlgebra.single g (1 : k) • v))
  map_add' u v := by
    simp only [smul_add, map_add, MonoidAlgebra.single_add, Finset.sum_add_distrib]
  map_smul' r v := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ hr₁ hr₂ =>
      simp only [add_smul, smul_add, map_add, MonoidAlgebra.single_add,
        Finset.sum_add_distrib, hr₁, hr₂]
    | single h c =>
      have hsc : MonoidAlgebra.single h c = c • MonoidAlgebra.single h (1 : k) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsc, RingHom.id_apply, smul_assoc, smul_assoc]
      have hcomm : ∀ g : G,
          MonoidAlgebra.single g (1 : k) • (c • (MonoidAlgebra.single h (1 : k) • v)) =
            c • (MonoidAlgebra.single g (1 : k) • (MonoidAlgebra.single h (1 : k) • v)) := by
        intro g
        rw [← algebraMap_smul k[G] c _, ← mul_smul, ← Algebra.commutes c _, mul_smul,
          algebraMap_smul]
      simp_rw [hcomm, map_smul, ← MonoidAlgebra.smul_single, ← Finset.smul_sum]
      congr 1
      rw [smul_eq_mul, Finset.mul_sum]
      have hmul : ∀ g : G,
          MonoidAlgebra.single h (1 : k) * MonoidAlgebra.single g⁻¹
              (f (MonoidAlgebra.single g (1 : k) • v)) =
            MonoidAlgebra.single (h * g⁻¹) (f (MonoidAlgebra.single g (1 : k) • v)) := by
        intro g
        rw [MonoidAlgebra.single_mul_single, one_mul]
      simp_rw [hmul]
      refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ ?_
      simp [mul_inv_rev, ← mul_smul, MonoidAlgebra.single_mul_single]

/-- Definitional expansion of `MonoidAlgebra.regularEmbeddingOfLinearForm`. -/
theorem regularEmbeddingOfLinearForm_def [IsScalarTower k k[G] V] (f : V →ₗ[k] k) :
    (regularEmbeddingOfLinearForm (G := G) f : V → MonoidAlgebra k G) =
      fun v ↦ ∑ g : G, MonoidAlgebra.single g⁻¹ (f (MonoidAlgebra.single g (1 : k) • v)) := by
  rfl

/-- Evaluation of `MonoidAlgebra.regularEmbeddingOfLinearForm`. -/
@[simp]
theorem regularEmbeddingOfLinearForm_apply [IsScalarTower k k[G] V] (f : V →ₗ[k] k) (v : V) :
    regularEmbeddingOfLinearForm (G := G) f v =
      ∑ g : G, MonoidAlgebra.single g⁻¹ (f (MonoidAlgebra.single g (1 : k) • v)) := by
  rfl

/-- The coefficient of `g : G` in `regularEmbeddingOfLinearForm f v` is `f (g⁻¹ • v)`. -/
theorem coeff_regularEmbeddingOfLinearForm [IsScalarTower k k[G] V]
    (f : V →ₗ[k] k) (v : V) (g : G) :
    (regularEmbeddingOfLinearForm (G := G) f v).coeff g =
      f (MonoidAlgebra.single g⁻¹ (1 : k) • v) := by
  rw [regularEmbeddingOfLinearForm_apply, coeff_sum_single_inv]

/-- If $V$ is a simple $\mathbf{k}[G]$-module and $f : V \to_{\mathbf{k}} \mathbf{k}$ is nonzero,
then `regularEmbeddingOfLinearForm f` is injective. -/
theorem regularEmbeddingOfLinearForm_injective [IsScalarTower k k[G] V] [IsSimpleModule k[G] V]
    {f : V →ₗ[k] k} (hf : f ≠ 0) :
    Function.Injective (regularEmbeddingOfLinearForm (G := G) f) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  have hspan := span_single_smul_eq_top_of_isSimpleModule (k := k) (G := G) hv0
  apply hf
  ext w
  have hw : w ∈ Submodule.span k (Set.range fun g : G ↦ MonoidAlgebra.single g (1 : k) • v) := by
    rw [hspan]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨g, rfl⟩
    have hc := coeff_regularEmbeddingOfLinearForm (G := G) f v g⁻¹
    rw [hv, MonoidAlgebra.coeff_zero, inv_inv] at hc
    exact hc.symm
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

end FintypeGroup

end SimpleOrbitAndEmbedding

section FieldSimpleEmbedding

variable {k G V : Type*} [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
  [Module k[G] V] [IsScalarTower k k[G] V] [IsSimpleModule k[G] V]

/-- Over an arbitrary field $\mathbf{k}$ and finite group $G$, any simple
$\mathbf{k}[G]$-module admits an injective $\mathbf{k}[G]$-linear map into $\mathbf{k}[G]$. -/
theorem exists_injective_linearMap_regular_of_isSimpleModule :
    ∃ α : V →ₗ[k[G]] MonoidAlgebra k G, Function.Injective α := by
  cases nonempty_fintype G
  have : Nontrivial V := IsSimpleModule.nontrivial k[G] V
  obtain ⟨f, hf⟩ := exists_ne (0 : V →ₗ[k] k)
  exact ⟨regularEmbeddingOfLinearForm f, regularEmbeddingOfLinearForm_injective hf⟩

/-- Over an arbitrary field $\mathbf{k}$ and finite group $G$, any simple
$\mathbf{k}[G]$-module is $\mathbf{k}[G]$-linearly isomorphic to a $\mathbf{k}[G]$-submodule
(left ideal) of $\mathbf{k}[G]$. -/
theorem exists_linearEquiv_submodule_regular_of_isSimpleModule :
    ∃ I : Submodule k[G] (MonoidAlgebra k G), Nonempty (V ≃ₗ[k[G]] I) := by
  obtain ⟨α, hα⟩ := exists_injective_linearMap_regular_of_isSimpleModule (k := k) (G := G) (V := V)
  exact ⟨LinearMap.range α, ⟨LinearEquiv.ofInjective α hα⟩⟩

end FieldSimpleEmbedding

end MonoidAlgebra

namespace Representation

section IrreducibleOrbitAndEmbedding

/-- In any irreducible representation $\rho$ of $G$ over $\mathbf{k}$, the $\mathbf{k}$-span of
the $G$-orbit $\{\rho(g) v \mid g \in G\}$ of any nonzero vector $v \in V$ equals $V$. -/
theorem span_apply_eq_top_of_isIrreducible
    {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) [Representation.IsIrreducible ρ] {v : V} (hv : v ≠ 0) :
    Submodule.span k (Set.range fun g : G ↦ ρ g v) = ⊤ := by
  have : IsSimpleModule k[G] ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp ‹_›
  have hv' : (ρ.asModuleEquiv.symm v : ρ.asModule) ≠ 0 := by
    intro h0
    exact hv (ρ.asModuleEquiv.symm.injective (h0.trans (map_zero _).symm))
  have hspan :=
    MonoidAlgebra.span_single_smul_eq_top_of_isSimpleModule (k := k) (G := G) hv'
  have hmap := congrArg (Submodule.map ρ.asModuleEquiv.toLinearMap) hspan
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at hmap
  have hrange : ρ.asModuleEquiv.toLinearMap ''
      (Set.range fun g : G ↦ MonoidAlgebra.single g (1 : k) • ρ.asModuleEquiv.symm v) =
      Set.range fun g : G ↦ ρ g v := by
    ext x
    simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_coe]
    have hact : ∀ g : G,
        ρ.asModuleEquiv (MonoidAlgebra.single g (1 : k) • ρ.asModuleEquiv.symm v) = ρ g v := by
      intro g
      have hsmul : MonoidAlgebra.single g (1 : k) • ρ.asModuleEquiv.symm v =
          (1 : k) • ρ g (ρ.asModuleEquiv (ρ.asModuleEquiv.symm v)) :=
        Representation.single_smul ρ 1 g (ρ.asModuleEquiv.symm v)
      rw [hsmul, one_smul, LinearEquiv.apply_symm_apply]
      exact Representation.asModuleEquiv_apply (ρ g v : ρ.asModule)
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (hact g).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨MonoidAlgebra.single g (1 : k) • ρ.asModuleEquiv.symm v, ⟨g, rfl⟩, hact g⟩
  rwa [hrange] at hmap

section FintypeGroup

variable {k G V : Type*} [CommRing k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]

/-- Given a $\mathbf{k}$-linear functional $f : V \to_{\mathbf{k}} \mathbf{k}$ on a
$G$-representation $\rho$ ($G$ finite), `regularIntertwiningOfLinearForm ρ f` is the
intertwining map $\rho \to \mathrm{leftRegular}\,\mathbf{k}\,G$ sending
$v \mapsto \sum_{g \in G} f(\rho(g) v)\, g^{-1}$. -/
noncomputable def regularIntertwiningOfLinearForm
    (ρ : Representation k G V) (f : V →ₗ[k] k) :
    ρ.IntertwiningMap (Representation.leftRegular k G) where
  toLinearMap :=
    { toFun := fun v ↦ ∑ g : G, MonoidAlgebra.single g⁻¹ (f (ρ g v))
      map_add' := fun u v ↦ by
        simp only [map_add, MonoidAlgebra.single_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [map_smul, RingHom.id_apply, ← MonoidAlgebra.smul_single, ← Finset.smul_sum] }
  isIntertwining' h := by
    apply LinearMap.ext
    intro v
    let L : k[G] →+ k[G] := (Representation.leftRegular k G h).toAddMonoidHom
    change (∑ g : G, MonoidAlgebra.single g⁻¹ (f (ρ g (ρ h v)))) =
      L (∑ g : G, MonoidAlgebra.single g⁻¹ (f (ρ g v)))
    have hmap : L (∑ g : G, MonoidAlgebra.single g⁻¹ (f (ρ g v))) =
        ∑ g : G, L (MonoidAlgebra.single g⁻¹ (f (ρ g v))) :=
      map_sum L _ Finset.univ
    rw [hmap]
    change (∑ g : G, MonoidAlgebra.single g⁻¹ (f (ρ g (ρ h v)))) =
      ∑ g : G, Representation.leftRegular k G h (MonoidAlgebra.single g⁻¹ (f (ρ g v)))
    simp_rw [Representation.ofMulAction_single, smul_eq_mul, ← mul_apply_eq_comp, ← map_mul]
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ ?_
    simp [mul_inv_rev]

/-- Definitional expansion of `Representation.regularIntertwiningOfLinearForm`. -/
theorem regularIntertwiningOfLinearForm_def
    (ρ : Representation k G V) (f : V →ₗ[k] k) :
    (regularIntertwiningOfLinearForm ρ f : V → MonoidAlgebra k G) =
      fun v ↦ ∑ g : G, MonoidAlgebra.single g⁻¹ (f (ρ g v)) := by
  rfl

/-- Evaluation of `Representation.regularIntertwiningOfLinearForm`. -/
@[simp]
theorem regularIntertwiningOfLinearForm_apply
    (ρ : Representation k G V) (f : V →ₗ[k] k) (v : V) :
    regularIntertwiningOfLinearForm ρ f v =
      ∑ g : G, MonoidAlgebra.single g⁻¹ (f (ρ g v)) := by
  rfl

/-- If $\rho$ is an irreducible $G$-representation and $f : V \to_{\mathbf{k}} \mathbf{k}$ is
nonzero, then `regularIntertwiningOfLinearForm ρ f` is injective. -/
theorem regularIntertwiningOfLinearForm_injective
    {k' G' V' : Type*} [Field k'] [Group G'] [Fintype G'] [AddCommGroup V'] [Module k' V']
    (ρ : Representation k' G' V') [Representation.IsIrreducible ρ]
    {f : V' →ₗ[k'] k'} (hf : f ≠ 0) :
    Function.Injective (regularIntertwiningOfLinearForm ρ f) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  have hspan := span_apply_eq_top_of_isIrreducible ρ hv0
  apply hf
  ext w
  have hw : w ∈ Submodule.span k' (Set.range fun g : G' ↦ ρ g v) := by
    rw [hspan]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨g, rfl⟩
    have hc : (regularIntertwiningOfLinearForm ρ f v).coeff g⁻¹ = f (ρ g v) := by
      rw [regularIntertwiningOfLinearForm_apply, MonoidAlgebra.coeff_sum_single_inv, inv_inv]
    rw [hv, MonoidAlgebra.coeff_zero] at hc
    exact hc.symm
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

end FintypeGroup

end IrreducibleOrbitAndEmbedding

section FieldIrreducibleEmbedding

variable {k G V : Type*} [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) [Representation.IsIrreducible ρ]

/-- Over an arbitrary field $\mathbf{k}$ and finite group $G$, any irreducible representation
$\rho$ admits an injective intertwining map into the left regular representation
`Representation.leftRegular k G`. -/
theorem exists_injective_intertwiningMap_leftRegular_of_isIrreducible :
    ∃ φ : ρ.IntertwiningMap (Representation.leftRegular k G), Function.Injective φ := by
  cases nonempty_fintype G
  have : IsSimpleModule k[G] ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp ‹_›
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial k[G] ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.injective.nontrivial
  obtain ⟨f, hf⟩ := exists_ne (0 : V →ₗ[k] k)
  exact ⟨regularIntertwiningOfLinearForm ρ f, regularIntertwiningOfLinearForm_injective ρ hf⟩

/-- Over an arbitrary field $\mathbf{k}$ and finite group $G$, any irreducible representation
$\rho$ is isomorphic to a subrepresentation of `Representation.leftRegular k G`. -/
theorem exists_equiv_subrepresentation_leftRegular_of_isIrreducible :
    ∃ U : Subrepresentation (Representation.leftRegular k G),
      Nonempty (ρ.Equiv U.toRepresentation) := by
  obtain ⟨φ, hφ⟩ := exists_injective_intertwiningMap_leftRegular_of_isIrreducible ρ
  exact ⟨φ.range, ⟨φ.equivOfRange hφ rfl⟩⟩

end FieldIrreducibleEmbedding

end Representation
