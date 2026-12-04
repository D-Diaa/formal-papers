/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Modular.FrobeniusFixed.Basic

import PaperLib.RepresentationTheory.Modular.FrobeniusFixed.WeightDecomposition
import TauCeti.Data.Fintype.Fiber

/-!
# Krull--Schmidt Multiset Invariant and Finiteness of Frobenius-Fixed Representations

Grounded under standard Lean axioms, this module constructs the canonical Krull--Schmidt multiset
bijection on isomorphism classes of finite-dimensional continuous discrete representations of
$K \times \mathrm{Multiplicative}\,\mathbb{Z}_p$ and deduces finiteness of $p^e$-Frobenius-fixed
representation classes and matrix conjugacy classes ($e \ge 1$):

1. **Multiset invariant and Frobenius equivariance**:
   block parameters `PaperLib.Rep.ProdPadicBlockParam`, the character Frobenius automorphism
   `PaperLib.Rep.charFrobEquiv` (with evaluation `PaperLib.Rep.charFrobEquiv_apply_apply`),
   direct-sum closure (`PaperLib.Rep.isFinDimContDiscrete_directSum`) and reindexing
   (`PaperLib.Rep.directSumReindexIso`), the assembly map
   `PaperLib.Rep.multisetToProdPadicIsoClass` (with list evaluation
   `PaperLib.Rep.multisetToProdPadicIsoClass_ofList`), the canonical bijection
   `PaperLib.Rep.prodPadicIsoClassEquivMultiset`, the dimension formula
   `PaperLib.Rep.finrankIsoClass_eq_sum_multiset`, and Frobenius equivariance
   `PaperLib.Rep.prodPadicIsoClassEquivMultiset_frobTwist`.
2. **Finiteness of Frobenius-fixed representations**:
   finiteness of $r$-dimensional Frobenius-fixed isomorphism classes
   (`PaperLib.Rep.finite_frobFixed_contDiscreteIsoClass`) and $\mathrm{GL}_r(k)$-conjugacy classes
   (`PaperLib.Rep.finite_frobFixed_contMatrixRepIsoClass`) for any $K$ with prime-to-$p$ open
   quotients and finitely many bounded-exponent continuous characters, together with the
   unconditional specializations
   `PaperLib.Rep.finite_frobFixed_primeToPPadicTorus_contDiscreteIsoClass` and
   `PaperLib.Rep.finite_frobFixed_primeToPPadicTorus_contMatrixRepIsoClass` to
   $\widehat{\mathbb{Z}}^{(p), 2} \times \mathbb{Z}_p$.

## Main definitions

- `PaperLib.Rep.ProdPadicBlockParam`, `PaperLib.Rep.charFrobEquiv`,
  `PaperLib.Rep.directSumReindexIso`, `PaperLib.Rep.multisetToProdPadicIsoClass`,
  `PaperLib.Rep.prodPadicIsoClassEquivMultiset`.

## Main results

- `PaperLib.Rep.charFrobEquiv_apply_apply`, `PaperLib.Rep.isFinDimContDiscrete_directSum`,
  `PaperLib.Rep.multisetToProdPadicIsoClass_ofList`,
  `PaperLib.Rep.finrankIsoClass_eq_sum_multiset`,
  `PaperLib.Rep.prodPadicIsoClassEquivMultiset_frobTwist`.
- `PaperLib.Rep.finite_frobFixed_contDiscreteIsoClass`,
  `PaperLib.Rep.finite_frobFixed_contMatrixRepIsoClass`,
  `PaperLib.Rep.finite_frobFixed_primeToPPadicTorus_contDiscreteIsoClass`,
  `PaperLib.Rep.finite_frobFixed_primeToPPadicTorus_contMatrixRepIsoClass`.

## References

- [S. Lang, *Algebra*][serge_lang_algebra] (3rd ed., 2002), Springer, Ch. V & Ch. XVII,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
- [N. Jacobson, *Basic Algebra II*][jacobson1989] (2nd ed., 1989), W. H. Freeman, Ch. 3 & Ch. 5,
  ISBN 0-7167-1933-9, MR1009787.

## Tags

modular representation, Krull-Schmidt, Frobenius twist, profinite group, p-adic integers
-/

public section

open CategoryTheory DirectSum

namespace PaperLib.Rep

open _root_.Rep
  (ContMatrixRepIsoClass FinDimContDiscreteIsoClass IsFinDimContDiscrete
    contMatrixRepIsoClassEquiv contMatrixRepIsoClassEquiv_frobTwist directSum directSumIsoCongr
    exists_directSum_prodPadicBlock exists_perm_of_directSum_prodPadicBlock finrankIsoClass
    finrankIsoClass_mk frobTwistIsoClass frobTwistIsoClass_mk frobTwistMatrixIsoClass
    isFinDimContDiscrete_externalCharTwist isFinDimContDiscrete_ofMatrixRep prodPadicBlock)

section MultisetFiniteness

universe u v

/-- Parameters $(\chi, m)$ ($m \ge 1$) indexing indecomposable building blocks $B(\chi, m)$. -/
abbrev ProdPadicBlockParam (k : Type v) [Field k] [TopologicalSpace k]
    (K : Type u) [Group K] [TopologicalSpace K] : Type (max u v) :=
  (K →ₜ* kˣ) × {m : ℕ // 1 ≤ m}

/-- $p^e$-Frobenius automorphism $\chi \mapsto \chi^{p^e}$ on continuous characters `K →ₜ* kˣ`. -/
noncomputable def charFrobEquiv (k : Type v) (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] : (K →ₜ* kˣ) ≃* (K →ₜ* kˣ) :=
  let σ : kˣ ≃* kˣ := Units.mapEquiv (iterateFrobeniusEquiv k p e).toMulEquiv
  { toFun := fun χ ↦
      { toFun := fun x ↦ σ (χ x), map_one' := by simp, map_mul' := fun _ _ ↦ by simp [map_mul]
        continuous_toFun := continuous_of_discreteTopology.comp χ.continuous }
    invFun := fun χ ↦
      { toFun := fun x ↦ σ.symm (χ x), map_one' := by simp, map_mul' := fun _ _ ↦ by simp [map_mul]
        continuous_toFun := continuous_of_discreteTopology.comp χ.continuous }
    left_inv := fun χ ↦ DFunLike.ext _ _ fun x ↦ σ.symm_apply_apply (χ x)
    right_inv := fun χ ↦ DFunLike.ext _ _ fun x ↦ σ.apply_symm_apply (χ x)
    map_mul' := fun χ₁ χ₂ ↦ DFunLike.ext _ _ fun x ↦ map_mul σ (χ₁ x) (χ₂ x) }

/-- Evaluating the $p^e$-Frobenius automorphism `PaperLib.Rep.charFrobEquiv` on a continuous
character $\chi : K \to_{\mathrm{t}\ast} k^\times$ raises each value $\chi(x)$ to the
$p^e$-th power. -/
@[simp, grind =]
theorem charFrobEquiv_apply_apply (k : Type v) (p e : ℕ) [Field k] [IsAlgClosed k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] (χ : K →ₜ* kˣ) (x : K) :
    charFrobEquiv k p e χ x = χ x ^ (p ^ e) := by
  exact Units.ext rfl

private lemma charFrobEquiv_iterate_apply (k : Type v) (p e d : ℕ) [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] (χ : K →ₜ* kˣ) (x : K) :
    (charFrobEquiv k p e)^[d] χ x = χ x ^ (p ^ (d * e)) := by
  induction d generalizing χ with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, ih, charFrobEquiv_apply_apply, ← pow_mul, ← pow_add,
      Nat.succ_mul, add_comm]

/-- Finite direct sums preserve `IsFinDimContDiscrete`. -/
theorem isFinDimContDiscrete_directSum {k : Type v} [Field k]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {s : ℕ}
    (P : Fin s → _root_.Rep.{v} k G) (hP : ∀ i, (P i).IsFinDimContDiscrete) :
    (directSum P).IsFinDimContDiscrete := by
  have : ∀ i, Module.Finite k (P i) := fun i ↦ (hP i).1
  refine ⟨Module.Finite.equiv (DirectSum.linearEquivFunOnFintype k (Fin s) fun i ↦ (P i).V).symm,
    Subgroup.isOpen_mono (H₁ := ⨅ i : Fin s, (P i).ρ.ker) (fun g hg ↦
      LinearMap.ext fun (f : ⨁ j : Fin s, (P j).V) ↦ DFinsupp.ext fun i ↦
        LinearMap.congr_fun (Subgroup.mem_iInf.mp hg i) (f i)) ?_⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun i ↦ (hP i).2

/-- Reindexing isomorphism for `Rep.directSum` along `σ : Fin s₁ ≃ Fin s₂`. -/
noncomputable def directSumReindexIso {k : Type v} [Semiring k] {G : Type u} [Monoid G]
    {s₁ s₂ : ℕ} (σ : Fin s₁ ≃ Fin s₂) (P : Fin s₂ → _root_.Rep.{v} k G) :
    directSum (fun i ↦ P (σ i)) ≅ directSum P :=
  let e : (⨁ j : Fin s₂, (P j).V) ≃ₗ[k] (⨁ i : Fin s₁, (P (σ i)).V) :=
    DirectSum.lequivCongrLeft k (M := fun j ↦ (P j).V) σ.symm
  _root_.Rep.mkIso <| .mk e.symm fun g ↦
    LinearMap.ext fun (f : ⨁ i : Fin s₁, (P (σ i)).V) ↦ e.injective <| by
      refine (e.apply_symm_apply _).trans (DFinsupp.ext fun i ↦ ?_)
      change (P (σ i)).ρ g (f i) = (P (σ i)).ρ g ((e (e.symm f)) i)
      rw [e.apply_symm_apply]

/-- Assembly map sending a multiset of block parameters $(\chi, m)$ to the isomorphism class of
the corresponding finite direct sum in `FinDimContDiscreteIsoClass`. -/
noncomputable def multisetToProdPadicIsoClass (k : Type v) (p : ℕ) [Field k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] :
    Multiset (ProdPadicBlockParam k K) →
      FinDimContDiscreteIsoClass k (K × Multiplicative ℤ_[p]) :=
  Quotient.lift
    (fun l : List (ProdPadicBlockParam k K) ↦
      ⟦⟨directSum fun i : Fin l.length ↦ prodPadicBlock k p (l[i.1]).1 (l[i.1]).2.1,
        isFinDimContDiscrete_directSum _ fun i ↦
          isFinDimContDiscrete_externalCharTwist (l[i.1]).1
            (isFinDimContDiscrete_ofMatrixRep
              (PadicInt.padicJordanMatrixRep k p (l[i.1]).2.1))⟩⟧)
    fun l₁ l₂ hperm ↦ by
      have hocc : ∀ a, Function.occCount (fun i : Fin l₁.length ↦ l₁[i.1]) a =
          Function.occCount (fun j : Fin l₂.length ↦ l₂[j.1]) a := fun a ↦ by
        classical
        rw [Function.occCount_eq_count_map_univ, Function.occCount_eq_count_map_univ,
          Fin.univ_val_map, Fin.univ_val_map, List.ofFn_getElem, List.ofFn_getElem,
          Multiset.coe_eq_coe.mpr hperm]
      obtain ⟨σ, hσ⟩ := Function.exists_equiv_of_occCount_eq hocc
      have hσ' : ∀ i : Fin l₁.length, l₂[(σ i).1] = l₁[i.1] := congrFun hσ
      exact Quotient.sound ⟨(directSumIsoCongr fun i ↦ eqToIso (by rw [hσ' i])) ≪≫
        directSumReindexIso σ (fun j ↦ prodPadicBlock k p (l₂[j.1]).1 (l₂[j.1]).2.1)⟩

/-- On a multiset presented as a list of block parameters $(\chi_i, m_i)$,
`PaperLib.Rep.multisetToProdPadicIsoClass` evaluates to the isomorphism class of the finite direct
sum $\bigoplus_i B(\chi_i, m_i)$. -/
@[simp, grind =]
theorem multisetToProdPadicIsoClass_ofList (k : Type v) (p : ℕ) [Field k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    (l : List (ProdPadicBlockParam k K)) :
    multisetToProdPadicIsoClass k p (Multiset.ofList l) =
      ⟦⟨directSum fun i : Fin l.length ↦ prodPadicBlock k p (l[i.1]).1 (l[i.1]).2.1,
        isFinDimContDiscrete_directSum _ fun i ↦
          isFinDimContDiscrete_externalCharTwist (l[i.1]).1
            (isFinDimContDiscrete_ofMatrixRep
              (PadicInt.padicJordanMatrixRep k p (l[i.1]).2.1))⟩⟧ := by
  rfl

private lemma multisetToProdPadicIsoClass_bijective (k : Type v) (p : ℕ) [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    (hK : TopologicalGroup.HasPrimeToPOpenQuotients p K) :
    Function.Bijective (multisetToProdPadicIsoClass k p (K := K)) := by
  refine ⟨fun S₁ S₂ ↦ Quotient.inductionOn₂ S₁ S₂ fun l₁ l₂ heq ↦ ?_,
    fun c ↦ Quotient.inductionOn c fun M ↦ ?_⟩
  · obtain ⟨e⟩ := Quotient.exact heq
    obtain ⟨σ, hσ⟩ := exists_perm_of_directSum_prodPadicBlock k p
      (fun i ↦ (l₁[i.1]).2.2) (fun j ↦ (l₂[j.1]).2.2) ⟨e⟩
    have hσ' : ∀ i : Fin l₁.length, l₂[(σ i).1] = l₁[i.1] :=
      fun i ↦ Prod.ext (hσ i).1 (Subtype.ext (hσ i).2)
    calc (Multiset.ofList l₁ : Multiset _)
        = Finset.univ.val.map fun i : Fin l₁.length ↦ l₁[i.1] := by
          rw [Fin.univ_val_map, List.ofFn_getElem]
      _ = (Finset.univ.val.map σ).map fun j : Fin l₂.length ↦ l₂[j.1] := by
          rw [Multiset.map_map]
          exact Multiset.map_congr rfl fun i _ ↦ (hσ' i).symm
      _ = Multiset.ofList l₂ := by
          rw [Multiset.map_univ_val_equiv, Fin.univ_val_map, List.ofFn_getElem]
  · obtain ⟨s, χ, m, hm, ⟨eM⟩⟩ := exists_directSum_prodPadicBlock k p hK M.1 M.2
    let l : List (ProdPadicBlockParam k K) := List.ofFn fun i : Fin s ↦ (χ i, ⟨m i, hm i⟩)
    let σ : Fin l.length ≃ Fin s := finCongr List.length_ofFn
    have hidx : ∀ i : Fin l.length, l[i.1] = (χ (σ i), ⟨m (σ i), hm (σ i)⟩) := fun i ↦ by
      simp only [l, σ, List.getElem_ofFn, finCongr_apply]
      rfl
    exact ⟨Multiset.ofList l, Quotient.sound
      ⟨(directSumIsoCongr fun i ↦ eqToIso (by rw [hidx i])) ≪≫
        directSumReindexIso σ (fun j ↦ prodPadicBlock k p (χ j) (m j)) ≪≫ eM.symm⟩⟩

/-- Canonical Krull--Schmidt multiset bijection between isomorphism classes in
`FinDimContDiscreteIsoClass k (K × Multiplicative ℤ_[p])` and finite multisets of pairs
$(\chi, m) \in (K \to_{\mathrm{t}\ast} k^\times) \times \{m \ge 1\}$. -/
noncomputable def prodPadicIsoClassEquivMultiset (k : Type v) (p : ℕ) [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    (hK : TopologicalGroup.HasPrimeToPOpenQuotients p K) :
    FinDimContDiscreteIsoClass k (K × Multiplicative ℤ_[p]) ≃
      Multiset (ProdPadicBlockParam k K) :=
  (Equiv.ofBijective (multisetToProdPadicIsoClass k p)
    (multisetToProdPadicIsoClass_bijective k p hK)).symm

/-- Evaluating the inverse of `PaperLib.Rep.prodPadicIsoClassEquivMultiset` recovers the assembly
map `PaperLib.Rep.multisetToProdPadicIsoClass`. -/
@[simp]
theorem prodPadicIsoClassEquivMultiset_symm_apply (k : Type v) (p : ℕ) [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    (hK : TopologicalGroup.HasPrimeToPOpenQuotients p K)
    (S : Multiset (ProdPadicBlockParam k K)) :
    (prodPadicIsoClassEquivMultiset k p hK).symm S = multisetToProdPadicIsoClass k p S := by
  rfl

/-- Dimension formula $\dim_k c = \sum_{(\chi, m) \in \mathrm{Mult}(c)} m$. -/
theorem finrankIsoClass_eq_sum_multiset (k : Type v) (p : ℕ) [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    (hK : TopologicalGroup.HasPrimeToPOpenQuotients p K)
    (c : FinDimContDiscreteIsoClass k (K × Multiplicative ℤ_[p])) :
    finrankIsoClass c =
      ((prodPadicIsoClassEquivMultiset k p hK c).map fun b ↦ b.2.1).sum := by
  let S := prodPadicIsoClassEquivMultiset k p hK c
  have hc : c = multisetToProdPadicIsoClass k p S :=
    ((prodPadicIsoClassEquivMultiset k p hK).symm_apply_apply c).symm
  obtain ⟨l, hl⟩ : ∃ l : List (ProdPadicBlockParam k K), Multiset.ofList l = S :=
    ⟨S.toList, Multiset.coe_toList S⟩
  change finrankIsoClass c = (S.map fun b ↦ b.2.1).sum
  rw [hc, ← hl, multisetToProdPadicIsoClass_ofList, finrankIsoClass_mk]
  have : ∀ i : Fin l.length, Module.Finite k (prodPadicBlock k p (l[i.1]).1 (l[i.1]).2.1) :=
    fun i ↦ inferInstanceAs (Module.Finite k (Fin (l[i.1]).2.1 → k))
  change Module.finrank k (⨁ i : Fin l.length, (prodPadicBlock k p (l[i.1]).1 (l[i.1]).2.1).V) = _
  have hofList : (Multiset.ofList l : Multiset _) =
      Finset.univ.val.map fun i : Fin l.length ↦ l[i.1] := by
    rw [Fin.univ_val_map, List.ofFn_getElem]
  rw [(DirectSum.linearEquivFunOnFintype k (Fin l.length) _).finrank_eq, Module.finrank_pi_fintype,
    hofList, Multiset.map_map]
  change (∑ i : Fin l.length, Module.finrank k (Fin (l[i.1]).2.1 → k)) =
    ∑ i : Fin l.length, (l[i.1]).2.1
  exact Finset.sum_congr rfl fun i _ ↦ Module.finrank_fin_fun k

private noncomputable def frobTwistDirectSumIso {k : Type v} (p e : ℕ) [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] {G : Type u} [Group G] {s : ℕ}
    (P : Fin s → _root_.Rep.{v} k G) :
    (directSum P).frobTwist p e ≅ directSum (fun i ↦ (P i).frobTwist p e) :=
  _root_.Rep.mkIso <| .mk
    { toFun := fun (v : FrobTwistSpace p e (⨁ j : Fin s, (P j).V)) ↦
        DFinsupp.equivFunOnFintype.symm fun i : Fin s ↦
          (⟨v.val i⟩ : FrobTwistSpace p e (P i).V)
      invFun := fun (f : ⨁ j : Fin s, FrobTwistSpace p e (P j).V) ↦
        (⟨DFinsupp.equivFunOnFintype.symm fun i : Fin s ↦ (f i).val⟩ :
          FrobTwistSpace p e (⨁ j : Fin s, (P j).V))
      left_inv := fun _ ↦ FrobTwistSpace.ext (DFinsupp.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ DFinsupp.ext fun _ ↦ FrobTwistSpace.ext rfl
      map_add' := fun _ _ ↦ DFinsupp.ext fun _ ↦ rfl
      map_smul' := fun a v ↦ DFinsupp.ext fun i ↦ FrobTwistSpace.ext
        (DirectSum.smul_apply ((iterateFrobeniusEquiv k p e).symm a) v.val i) }
    fun g ↦ LinearMap.ext fun (v : FrobTwistSpace p e (⨁ j : Fin s, (P j).V)) ↦
      DFinsupp.ext fun i ↦ FrobTwistSpace.ext <| by
        change ((Representation.directSum fun j ↦ (P j).ρ) g v.val) i = (P i).ρ g (v.val i)
        simp [Representation.directSum_apply, DirectSum.lmap_apply]

private noncomputable def frobTwistProdPadicBlockIso (k : Type v) (p e : ℕ) [Field k]
    [IsAlgClosed k] [CharP k p] [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] (χ : K →ₜ* kˣ) (m : ℕ) :
    (prodPadicBlock k p χ m).frobTwist p e ≅ prodPadicBlock k p (charFrobEquiv k p e χ) m :=
  _root_.Rep.mkIso <| .mk (FrobTwistSpace.piFinLinearEquiv p e m)
    fun ⟨x, z⟩ ↦ LinearMap.ext fun (v : FrobTwistSpace p e (Fin m → k)) ↦ funext fun a ↦ by
      let σ := iterateFrobeniusEquiv k p e
      have hJ := Matrix.GeneralLinearGroup.frobTwistMatrixRep_padicJordanMatrixRep k p e m
      let A : Matrix (Fin m) (Fin m) k :=
        (PadicInt.padicJordanMatrixRep k p m z : Matrix.GeneralLinearGroup _ k)
      change σ ((χ x : k) * (∑ b, A a b * v.val b)) =
        (χ x : k) ^ (p ^ e) * (∑ b, A a b * σ (v.val b))
      rw [map_mul, show σ (χ x : k) = (χ x : k) ^ (p ^ e) from rfl]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hAb : σ (A a b) = A a b :=
        congrFun (congrFun (congrArg
          (fun M : Matrix.GeneralLinearGroup _ k ↦ (M : Matrix _ _ k))
          (congrFun (congrArg DFunLike.coe hJ) z)) a) b
      rw [map_mul, hAb]

/-- Frobenius-twist multiset equivariance:
$\mathrm{Mult}(c^{(p^e)}) = \{(\chi^{p^e}, m) \mid (\chi, m) \in \mathrm{Mult}(c)\}$. -/
theorem prodPadicIsoClassEquivMultiset_frobTwist (k : Type v) (p e : ℕ) [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    (hK : TopologicalGroup.HasPrimeToPOpenQuotients p K)
    (c : FinDimContDiscreteIsoClass k (K × Multiplicative ℤ_[p])) :
    prodPadicIsoClassEquivMultiset k p hK (frobTwistIsoClass k p e c) =
      (prodPadicIsoClassEquivMultiset k p hK c).map (Prod.map (charFrobEquiv k p e) id) := by
  let S := prodPadicIsoClassEquivMultiset k p hK c
  have hc : c = multisetToProdPadicIsoClass k p S :=
    ((prodPadicIsoClassEquivMultiset k p hK).symm_apply_apply c).symm
  obtain ⟨l, hl⟩ : ∃ l : List (ProdPadicBlockParam k K), Multiset.ofList l = S :=
    ⟨S.toList, Multiset.coe_toList S⟩
  suffices frobTwistIsoClass k p e (multisetToProdPadicIsoClass k p (Multiset.ofList l)) =
      multisetToProdPadicIsoClass k p
        ((Multiset.ofList l).map (Prod.map (charFrobEquiv k p e) id)) by
    change prodPadicIsoClassEquivMultiset k p hK (frobTwistIsoClass k p e c) =
      S.map (Prod.map (charFrobEquiv k p e) id)
    rw [hc, ← hl, this]
    exact (prodPadicIsoClassEquivMultiset k p hK).apply_symm_apply
      ((Multiset.ofList l).map (Prod.map (charFrobEquiv k p e) id))
  let l' := l.map (Prod.map (charFrobEquiv k p e) id)
  change frobTwistIsoClass k p e (multisetToProdPadicIsoClass k p (Multiset.ofList l)) =
    multisetToProdPadicIsoClass k p (Multiset.ofList l')
  rw [multisetToProdPadicIsoClass_ofList, multisetToProdPadicIsoClass_ofList, frobTwistIsoClass_mk]
  let P := fun i : Fin l.length ↦ prodPadicBlock k p (l[i.1]).1 (l[i.1]).2.1
  let σ_len : Fin l.length ≃ Fin l'.length := finCongr (by simp [l'])
  exact Quotient.sound
    ⟨frobTwistDirectSumIso p e P ≪≫
      directSumIsoCongr (fun i ↦ frobTwistProdPadicBlockIso k p e (l[i.1]).1 (l[i.1]).2.1) ≪≫
      directSumIsoCongr (fun i ↦ eqToIso (by simp [l', σ_len])) ≪≫
      directSumReindexIso σ_len (fun j ↦ prodPadicBlock k p (l'[j.1]).1 (l'[j.1]).2.1)⟩

private lemma exists_iterate_eq_of_mem_multiset_of_map_eq {α : Type*} (e : α ≃ α) {S : Multiset α}
    (hmap : S.map e = S) {b : α} (hb : b ∈ S) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ S.card ∧ (e : α → α)^[d] b = b := by
  classical
  let eS : S.toFinset → S.toFinset := fun x ↦
    ⟨e x.1, Multiset.mem_toFinset.mpr <| by
      have hm := Multiset.mem_map_of_mem e (Multiset.mem_toFinset.mp x.2)
      rwa [hmap] at hm⟩
  have heS : Function.Injective eS := fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))
  let x₀ : S.toFinset := ⟨b, Multiset.mem_toFinset.mpr hb⟩
  have hper : x₀ ∈ Function.periodicPts eS := heS.mem_periodicPts x₀
  refine ⟨Function.minimalPeriod eS x₀, Function.minimalPeriod_pos_of_mem_periodicPts hper,
    (Function.minimalPeriod_le_card (f := eS) (x := x₀)).trans
      (by rw [Fintype.card_coe]; exact Multiset.toFinset_card_le S), ?_⟩
  have hsemi := Function.Semiconj.iterate_right (f := Subtype.val) (ga := eS) (gb := e)
    (fun _ ↦ rfl) (Function.minimalPeriod eS x₀) x₀
  exact hsemi.symm.trans (congrArg Subtype.val (Function.isPeriodicPt_minimalPeriod eS x₀))

private lemma finite_multiset_card_le_and_subset {α : Type*} {B : Set α} (hB : B.Finite) (r : ℕ) :
    {S : Multiset α | S.card ≤ r ∧ ∀ b ∈ S, b ∈ B}.Finite := by
  have : Finite B := hB
  let tupleToMset : (Σ s : Fin (r + 1), Fin s.1 → B) → Multiset α :=
    fun ⟨_, f⟩ ↦ Multiset.ofList (List.ofFn fun i ↦ (f i).1)
  refine (Set.finite_range tupleToMset).subset fun S ⟨hcard, hmem⟩ ↦ ?_
  let l := S.toList
  have hl_coe : (Multiset.ofList l : Multiset α) = S := Multiset.coe_toList S
  have hlen : l.length ≤ r := by
    have hc : S.card = l.length := by
      rw [← hl_coe]
      rfl
    exact hc ▸ hcard
  refine ⟨⟨⟨l.length, Nat.lt_succ_of_le hlen⟩,
    fun i ↦ ⟨l[i.1], hmem _ (hl_coe ▸ Multiset.mem_coe.mpr (List.getElem_mem _))⟩⟩, ?_⟩
  dsimp only [tupleToMset]
  rw [List.ofFn_getElem, hl_coe]

/-- Finiteness of $r$-dimensional isomorphism classes of continuous discrete $k$-representations of
$K \times \mathrm{Multiplicative}\,\mathbb{Z}_p$ fixed by the $p^e$-Frobenius twist ($e \ge 1$). -/
theorem finite_frobFixed_contDiscreteIsoClass (k : Type v) (p e r : ℕ) [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    (hK : TopologicalGroup.HasPrimeToPOpenQuotients p K)
    (hK_fin : TopologicalGroup.HasFiniteBoundedExpContChars k K) (he : 1 ≤ e) :
    {c : FinDimContDiscreteIsoClass k (K × Multiplicative ℤ_[p]) |
      finrankIsoClass c = r ∧ frobTwistIsoClass k p e c = c}.Finite := by
  -- Step 1: Bound the support of candidate multisets by a finite set `CharSet ×ˢ DimSet`.
  let CharSet : Set (K →ₜ* kˣ) :=
    ⋃ d ∈ Finset.Icc 1 r, {χ : K →ₜ* kˣ | ∀ x, χ x ^ (p ^ (d * e) - 1) = 1}
  have hChar_fin : CharSet.Finite :=
    (Finset.finite_toSet (Finset.Icc 1 r)).biUnion fun d hd ↦ by
      have hp_gt : 1 < p ^ (d * e) := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by
        have := Nat.mul_le_mul (Finset.mem_Icc.mp hd).1 he
        omega)
      exact hK_fin (p ^ (d * e) - 1) (by omega)
  let DimSet : Set {m : ℕ // 1 ≤ m} := {m | m.1 ≤ r}
  have hDim_fin : DimSet.Finite := Finite.of_injective
    (fun u : DimSet ↦ (⟨u.1.1, Nat.lt_succ_of_le u.2⟩ : Fin (r + 1)))
    fun _ _ heq ↦ Subtype.ext (Subtype.ext (congrArg Fin.val heq))
  have hMset_fin : {S : Multiset (ProdPadicBlockParam k K) |
      S.card ≤ r ∧ ∀ b ∈ S, b ∈ CharSet ×ˢ DimSet}.Finite :=
    finite_multiset_card_le_and_subset (hChar_fin.prod hDim_fin) r
  -- Step 2: Every Frobenius-fixed class maps under `prodPadicIsoClassEquivMultiset` into that
  -- finite multiset box, since each character has period `d ≤ r` under `charFrobEquiv k p e`.
  have hSub : (prodPadicIsoClassEquivMultiset k p hK) ''
      {c | finrankIsoClass c = r ∧ frobTwistIsoClass k p e c = c} ⊆
      {S | S.card ≤ r ∧ ∀ b ∈ S, b ∈ CharSet ×ˢ DimSet} := by
    rintro _ ⟨c, ⟨hdim, hfrob⟩, rfl⟩
    let S := prodPadicIsoClassEquivMultiset k p hK c
    have hsum : (S.map fun b ↦ b.2.1).sum = r := by
      rw [← finrankIsoClass_eq_sum_multiset k p hK c, hdim]
    have hcard_le : S.card ≤ r := by
      have h1 := Multiset.card_nsmul_le_sum (s := S.map fun b ↦ b.2.1) (a := 1) fun m hm ↦ by
        obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hm
        exact b.2.2
      simpa [hsum] using h1
    refine ⟨hcard_le, fun b hb ↦ ⟨?_, ?_⟩⟩
    · let eProd : ProdPadicBlockParam k K ≃ ProdPadicBlockParam k K :=
        (charFrobEquiv k p e).toEquiv.prodCongr (Equiv.refl _)
      have hmap_S : S.map eProd = S := by
        change S.map (Prod.map (charFrobEquiv k p e) id) = S
        rw [← prodPadicIsoClassEquivMultiset_frobTwist k p e hK c, hfrob]
      obtain ⟨d, hd1, hd_card, hiter⟩ := exists_iterate_eq_of_mem_multiset_of_map_eq eProd hmap_S hb
      have hiter_χ : (charFrobEquiv k p e)^[d] b.1 = b.1 :=
        (Function.Semiconj.iterate_right (f := Prod.fst) (ga := eProd)
          (gb := charFrobEquiv k p e) (fun _ ↦ rfl) d b).symm.trans (congrArg Prod.fst hiter)
      have hp_gt : 1 < p ^ (d * e) := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by
        have := Nat.mul_le_mul hd1 he
        omega)
      refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hd1, hd_card.trans hcard_le⟩) fun x ↦ ?_
      have hx := congrArg (fun χ : K →ₜ* kˣ ↦ χ x) hiter_χ
      rw [charFrobEquiv_iterate_apply] at hx
      have hpow_succ : b.1 x ^ (p ^ (d * e) - 1) * b.1 x = b.1 x ^ (p ^ (d * e)) := by
        rw [← pow_succ, Nat.sub_add_cancel hp_gt.le]
      exact mul_right_cancel (hpow_succ.trans (hx.trans (one_mul (b.1 x)).symm))
    · change b.2.1 ≤ r
      rw [← hsum]
      exact Multiset.le_sum_of_mem
        (Multiset.mem_map_of_mem (fun b' : ProdPadicBlockParam k K ↦ b'.2.1) hb)
  -- Step 3: Pull back finiteness along the injective equivalence `prodPadicIsoClassEquivMultiset`.
  exact (hMset_fin.subset hSub).of_finite_image
    (prodPadicIsoClassEquivMultiset k p hK).injective.injOn

/-- Finiteness of $\mathrm{GL}_r(k)$-conjugacy classes of continuous matrix representations
$K \times \mathrm{Multiplicative}\,\mathbb{Z}_p \to_{\mathrm{t}\ast} \mathrm{GL}_r(k)$ fixed by the
$p^e$-Frobenius twist ($e \ge 1$). -/
theorem finite_frobFixed_contMatrixRepIsoClass (k : Type v) (p e r : ℕ) [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    (hK : TopologicalGroup.HasPrimeToPOpenQuotients p K)
    (hK_fin : TopologicalGroup.HasFiniteBoundedExpContChars k K) (he : 1 ≤ e) :
    {q : ContMatrixRepIsoClass k (K × Multiplicative ℤ_[p]) r |
      frobTwistMatrixIsoClass k p e r q = q}.Finite := by
  let emb : ContMatrixRepIsoClass k (K × Multiplicative ℤ_[p]) r →
      FinDimContDiscreteIsoClass k (K × Multiplicative ℤ_[p]) :=
    fun q ↦ (contMatrixRepIsoClassEquiv k _ r q).1
  have hinj : Function.Injective emb :=
    Subtype.val_injective.comp (contMatrixRepIsoClassEquiv k _ r).injective
  have hSub : emb '' {q | frobTwistMatrixIsoClass k p e r q = q} ⊆
      {c | finrankIsoClass c = r ∧ frobTwistIsoClass k p e c = c} := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨(contMatrixRepIsoClassEquiv k _ r q).2, ?_⟩
    rw [← contMatrixRepIsoClassEquiv_frobTwist k p e _ r q, hq]
  exact ((finite_frobFixed_contDiscreteIsoClass k p e r hK hK_fin he).subset hSub).of_finite_image
    hinj.injOn

/-- Unconditional finiteness of $r$-dimensional isomorphism classes of continuous discrete
$k$-representations of $\widehat{\mathbb{Z}}^{(p), 2} \times \mathbb{Z}_p$ fixed by the
$p^e$-Frobenius twist ($e \ge 1$). -/
theorem finite_frobFixed_primeToPPadicTorus_contDiscreteIsoClass (k : Type v) (p e r : ℕ)
    [Field k] [IsAlgClosed k] [CharP k p] [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    (he : 1 ≤ e) :
    {c : FinDimContDiscreteIsoClass k
        (TopologicalGroup.PrimeToPPadicTorus p × Multiplicative ℤ_[p]) |
      finrankIsoClass c = r ∧ frobTwistIsoClass k p e c = c}.Finite :=
  finite_frobFixed_contDiscreteIsoClass k p e r
    (TopologicalGroup.hasPrimeToPOpenQuotients_primeToPPadicTorus p)
    (TopologicalGroup.hasFiniteBoundedExpContChars_primeToPPadicTorus k p) he

/-- Unconditional finiteness of $\mathrm{GL}_r(k)$-conjugacy classes of continuous matrix
representations $\widehat{\mathbb{Z}}^{(p), 2} \times \mathbb{Z}_p \to_{\mathrm{t}\ast}
\mathrm{GL}_r(k)$ fixed by the $p^e$-Frobenius twist ($e \ge 1$). -/
theorem finite_frobFixed_primeToPPadicTorus_contMatrixRepIsoClass (k : Type v) (p e r : ℕ)
    [Field k] [IsAlgClosed k] [CharP k p] [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    (he : 1 ≤ e) :
    {q : ContMatrixRepIsoClass k
        (TopologicalGroup.PrimeToPPadicTorus p × Multiplicative ℤ_[p]) r |
      frobTwistMatrixIsoClass k p e r q = q}.Finite :=
  finite_frobFixed_contMatrixRepIsoClass k p e r
    (TopologicalGroup.hasPrimeToPOpenQuotients_primeToPPadicTorus p)
    (TopologicalGroup.hasFiniteBoundedExpContChars_primeToPPadicTorus k p) he

end MultisetFiniteness

end PaperLib.Rep
