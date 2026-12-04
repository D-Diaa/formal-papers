module

public import PaperLib.RepresentationTheory.Modular.PadicJordan
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Character Weight Decomposition and Coprime-by-$p$-adic Block Classification

This module establishes the simultaneous continuous character weight decomposition and
Krull--Schmidt block decomposition (existence and permutation uniqueness) for continuous discrete
representations of $K \times \mathrm{Multiplicative}\,\mathbb{Z}_p$ over an algebraically closed
field $k$ of prime characteristic $p$ when $K$ has prime-to-$p$ open quotients:

1. **Character weight subrepresentations**:
   the weight subrepresentation `Rep.charWeightSubrep`, independence (`iSupIndep_charWeightSubrep`),
   spanning (`iSup_charWeightSubrep_eq_top`), internal direct-sum property
   (`isInternal_charWeightSubrep`), and canonical equivariant isomorphism
   `Rep.charWeightDirectSumEquiv`.
2. **Krull--Schmidt decomposition into blocks $B(\chi, m) = \chi \boxtimes J_m$**:
   existence (`Rep.exists_directSum_prodPadicBlock`) and permutation uniqueness
   (`Rep.exists_perm_of_directSum_prodPadicBlock`) for finite direct sums of indecomposable blocks
   with $m_i \ge 1$.

## Main declarations

- `Rep.charWeightSubrep`, `Rep.mem_charWeightSubrep_iff`, `Rep.iSupIndep_charWeightSubrep`,
  `Rep.iSup_charWeightSubrep_eq_top`, `Rep.isInternal_charWeightSubrep`,
  `Rep.charWeightDirectSumEquiv`.
- `Rep.exists_directSum_prodPadicBlock`, `Rep.exists_perm_of_directSum_prodPadicBlock`.
-/

@[expose] public section

open CategoryTheory DirectSum Polynomial

namespace Rep

section WeightDecomposition

universe u v w

private def finiteCharWeightSpace {k : Type v} [Field k] {A : Type*} [Group A] {V : Type v}
    [AddCommGroup V] [Module k V] (ρ : Representation k A V) (ψ : A →* kˣ) : Submodule k V :=
  ⨅ a : A, Module.End.eigenspace (ρ a : Module.End k V) (ψ a : k)

private lemma iSup_finiteCharWeightSpace_eq_top {k : Type v} {p : ℕ} [Field k] [IsAlgClosed k]
    [CharP k p] {A : Type*} [CommGroup A] (hndvd : ¬ p ∣ Nat.card A)
    {V : Type v} [AddCommGroup V] [Module k V] [Module.Finite k V] (ρ : Representation k A V) :
    (⨆ ψ : A →* kˣ, finiteCharWeightSpace ρ ψ) = ⊤ := by
  let f : A → Module.End k V := fun a ↦ ρ a
  have hsq : Squarefree (X ^ Nat.card A - 1 : k[X]) := by
    simpa only [map_one] using
      (Polynomial.separable_X_pow_sub_C' p (Nat.card A) (1 : k) hndvd one_ne_zero).squarefree
  have hss : ∀ a : A, (f a).IsSemisimple := fun a ↦
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq <| by
      have hpow : f a ^ Nat.card A = 1 := by
        rw [← map_pow ρ a (Nat.card A), pow_card_eq_one', map_one]
      simp [map_sub, map_pow, aeval_X, hpow]
  have hcomm : Pairwise fun a b : A ↦ Commute (f a) (f b) := fun a b _ ↦
    (ρ.map_mul a b).symm.trans (mul_comm a b ▸ ρ.map_mul b a)
  have htop_gen :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      f hcomm fun a ↦ Module.End.iSup_maxGenEigenspace_eq_top (f a)
  have hmax_eq : ∀ (a : A) (μ : k), (f a).maxGenEigenspace μ = (f a).eigenspace μ :=
    fun a μ ↦ (hss a).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  simp_rw [hmax_eq] at htop_gen
  rw [eq_top_iff, ← htop_gen]
  refine iSup_le fun φ ↦ ?_
  by_cases hbot : (⨅ a : A, (f a).eigenspace (φ a)) = ⊥
  · rw [hbot]; exact bot_le
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv_eig : ∀ a : A, ρ a v = φ a • v := fun a ↦
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv a)
    have hφ1 : φ 1 = 1 := sub_eq_zero.mp ((smul_eq_zero.mp <| by
      rw [sub_smul, ← hv_eig 1, map_one, one_apply_eq_self, one_smul, sub_self]).resolve_right hv0)
    have hφ_mul : ∀ a b : A, φ (a * b) = φ a * φ b := fun a b ↦
      sub_eq_zero.mp ((smul_eq_zero.mp <| by
        have hab : ρ (a * b) v = ρ a (ρ b v) := by rw [map_mul]; rfl
        rw [sub_smul, ← hv_eig (a * b), hab, hv_eig b, map_smul, hv_eig a, smul_smul,
          mul_comm (φ b), sub_self]).resolve_right hv0)
    have hφ_ne : ∀ a : A, φ a ≠ 0 := fun a ha0 ↦
      one_ne_zero (by rw [← hφ1, ← mul_inv_cancel a, hφ_mul, ha0, zero_mul])
    let ψ : A →* kˣ :=
      { toFun := fun a ↦ Units.mk0 (φ a) (hφ_ne a)
        map_one' := Units.ext hφ1
        map_mul' := fun a b ↦ Units.ext (hφ_mul a b) }
    have heq_sub : (⨅ a : A, (f a).eigenspace (φ a)) = finiteCharWeightSpace ρ ψ := by
      ext w; simp [finiteCharWeightSpace, ψ, f]
    rw [heq_sub]; exact le_iSup (finiteCharWeightSpace ρ) ψ

/-- Continuous character weight subrepresentation
$M_\chi = \{v \in M \mid \forall x \in K,\ (x, 1) \cdot v = \chi(x) v\}$ of
`M : Rep.{v} k (K × H)`. -/
def charWeightSubrep {k : Type v} [Field k] [TopologicalSpace k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] {H : Type w} [Group H]
    (χ : K →ₜ* kˣ) (M : Rep.{v} k (K × H)) : Subrepresentation M.ρ where
  toSubmodule := ⨅ x : K, Module.End.eigenspace (M.ρ (x, 1) : Module.End k M.V) (χ x : k)
  apply_mem_toSubmodule yh v hv := by
    rw [Submodule.mem_iInf] at hv ⊢
    intro x; rw [Module.End.mem_eigenspace_iff]
    have hc : (x, (1 : H)) * yh = yh * (x, 1) := Prod.ext (mul_comm x yh.1) (by simp)
    have heq := LinearMap.congr_fun (congrArg M.ρ hc) v
    simp only [map_mul, mul_apply_eq_comp] at heq
    change M.ρ (x, 1) (M.ρ yh v) = M.ρ yh (M.ρ (x, 1) v) at heq
    rw [heq, Module.End.mem_eigenspace_iff.mp (hv x), map_smul]

/-- Membership criterion for the continuous character weight subrepresentation: a vector
$v \in M$ lies in `Rep.charWeightSubrep χ M` if and only if $(x, 1) \cdot v = \chi(x) v$ for all
$x \in K$. -/
@[simp, grind =]
theorem mem_charWeightSubrep_iff {k : Type v} [Field k] [TopologicalSpace k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] {H : Type w} [Group H]
    (χ : K →ₜ* kˣ) (M : Rep.{v} k (K × H)) (v : M.V) :
    v ∈ charWeightSubrep χ M ↔ ∀ x : K, M.ρ (x, 1) v = (χ x : k) • v := by
  change v ∈ (⨅ x : K, Module.End.eigenspace (M.ρ (x, 1)) (χ x : k)) ↔ _
  simp [Submodule.mem_iInf]

/-- Independence (`iSupIndep`) of the continuous character weight subspaces on $K \times H$. -/
theorem iSupIndep_charWeightSubrep {k : Type v} [Field k] [TopologicalSpace k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] {H : Type w} [Group H]
    (M : Rep.{v} k (K × H)) :
    iSupIndep (fun χ : K →ₜ* kˣ ↦ (charWeightSubrep χ M).toSubmodule) := by
  let f : K → Module.End k M.V := fun x ↦ M.ρ (x, 1)
  have hmaps : ∀ x y : K, ∀ μ : k,
      Set.MapsTo (f x) ((f y).maxGenEigenspace μ) ((f y).maxGenEigenspace μ) := fun x y μ ↦
    Module.End.mapsTo_maxGenEigenspace_of_comm
      ((M.ρ.map_mul (y, 1) (x, 1)).symm.trans
        (by have hc : ((y, (1 : H)) * (x, 1)) = (x, 1) * (y, 1) :=
              Prod.ext (mul_comm y x) rfl
            rw [hc, M.ρ.map_mul])) μ
  have hind_gen := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f hmaps
  have hinj : Function.Injective (fun (χ : K →ₜ* kˣ) (x : K) ↦ (χ x : k)) := fun χ₁ χ₂ heq ↦
    DFunLike.ext χ₁ χ₂ fun x ↦ Units.ext (congrFun heq x)
  exact (hind_gen.comp hinj).mono fun χ ↦
    iInf_mono fun _ ↦ Module.End.eigenspace_le_maxGenEigenspace

/-- Under `HasPrimeToPOpenQuotients p K` over an algebraically closed field $k$ of characteristic
$p$, every finite-dimensional continuous discrete representation of $K \times H$ is spanned by its
character weight subspaces. -/
theorem iSup_charWeightSubrep_eq_top {k : Type v} {p : ℕ} [Field k] [IsAlgClosed k] [CharP k p]
    [TopologicalSpace k] {K : Type u} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    {H : Type w} [Group H] [TopologicalSpace H]
    (hK : TopologicalGroup.HasPrimeToPOpenQuotients p K)
    (M : Rep.{v} k (K × H)) (hM : M.IsFinDimContDiscrete) :
    (⨆ χ : K →ₜ* kˣ, (charWeightSubrep χ M).toSubmodule) = ⊤ := by
  have : Module.Finite k M.V := hM.1
  let ML : Rep.{v} k K := Rep.res (MonoidHom.inl K H) M
  have hU_open : IsOpen (ML.ρ.ker : Set K) :=
    hM.2.preimage (continuous_id.prodMk continuous_const)
  have hndvd : ¬ p ∣ Nat.card (K ⧸ ML.ρ.ker) := hK.not_dvd_card_quotient hU_open
  have : Representation.IsTrivial (ML.ρ.comp ML.ρ.ker.subtype) := ⟨fun g ↦ g.2⟩
  let ρA : Representation k (K ⧸ ML.ρ.ker) M.V := ML.ρ.ofQuotient ML.ρ.ker
  have htopA := iSup_finiteCharWeightSpace_eq_top hndvd ρA
  rw [eq_top_iff]; intro v _
  have hvA : v ∈ ⨆ ψ : K ⧸ ML.ρ.ker →* kˣ, finiteCharWeightSpace ρA ψ := htopA ▸ Submodule.mem_top
  refine Submodule.iSup_induction (finiteCharWeightSpace ρA)
    (motive := fun x ↦ x ∈ ⨆ χ : K →ₜ* kˣ, (charWeightSubrep χ M).toSubmodule) hvA
    (fun ψ w hw ↦ ?_) (Submodule.zero_mem _) (fun _ _ ↦ Submodule.add_mem _)
  let fψ : K →* kˣ := ψ.comp (QuotientGroup.mk' ML.ρ.ker)
  let χ : K →ₜ* kˣ := ⟨fψ, fψ.continuous_of_isOpen_ker <| Subgroup.isOpen_mono (fun x hx ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff x).mpr hx, map_one]) hU_open⟩
  have hw_mem : w ∈ (charWeightSubrep χ M).toSubmodule :=
    (mem_charWeightSubrep_iff χ M w).mpr fun x ↦
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hw (QuotientGroup.mk' _ x))
  exact Submodule.mem_iSup_of_mem χ hw_mem

/-- Internal direct-sum decomposition of `M : Rep.{v} k (K × H)` into its continuous character
weight subspaces. -/
theorem isInternal_charWeightSubrep {k : Type v} {p : ℕ} [Field k] [IsAlgClosed k] [CharP k p]
    [TopologicalSpace k] {K : Type u} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    {H : Type w} [Group H] [TopologicalSpace H] [DecidableEq (K →ₜ* kˣ)]
    (hK : TopologicalGroup.HasPrimeToPOpenQuotients p K)
    (M : Rep.{v} k (K × H)) (hM : M.IsFinDimContDiscrete) :
    DirectSum.IsInternal (fun χ : K →ₜ* kˣ ↦ (charWeightSubrep χ M).toSubmodule) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_charWeightSubrep M) (iSup_charWeightSubrep_eq_top hK M hM)

/-- Canonical $(K \times H)$-equivariant isomorphism $(\bigoplus_\chi M_\chi) \simeq M$ of
representations. -/
noncomputable def charWeightDirectSumEquiv {k : Type v} {p : ℕ} [Field k] [IsAlgClosed k]
    [CharP k p] [TopologicalSpace k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    {H : Type w} [Group H] [TopologicalSpace H]
    (hK : TopologicalGroup.HasPrimeToPOpenQuotients p K)
    (M : Rep.{v} k (K × H)) (hM : M.IsFinDimContDiscrete) :
    (Representation.directSum fun χ : K →ₜ* kˣ ↦ (charWeightSubrep χ M).toRepresentation).Equiv
      M.ρ := by
  classical
  let W : (K →ₜ* kˣ) → Submodule k M.V := fun χ ↦ (charWeightSubrep χ M).toSubmodule
  let eL := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) (isInternal_charWeightSubrep hK M hM)
  refine Representation.Equiv.mk eL fun yh ↦ LinearMap.ext fun f ↦ ?_
  change DirectSum.coeLinearMap W
      ((Representation.directSum fun χ ↦ (charWeightSubrep χ M).toRepresentation) yh f) =
    M.ρ yh (DirectSum.coeLinearMap W f)
  induction f using DirectSum.induction_on with
  | zero => simp
  | of χ w =>
    have h1 : (Representation.directSum fun i ↦ (charWeightSubrep i M).toRepresentation) yh
        (DirectSum.lof k (K →ₜ* kˣ) (fun i ↦ W i) χ w) =
        DirectSum.lof k (K →ₜ* kˣ) (fun i ↦ W i) χ ((charWeightSubrep χ M).toRepresentation yh w) :=
      DirectSum.lmap_lof (fun i ↦ (charWeightSubrep i M).toRepresentation yh) χ w
    change DirectSum.coeLinearMap W
        ((Representation.directSum fun i ↦ (charWeightSubrep i M).toRepresentation) yh
          (DirectSum.lof k (K →ₜ* kˣ) (fun i ↦ W i) χ w)) =
      M.ρ yh (DirectSum.coeLinearMap W (DirectSum.lof k (K →ₜ* kˣ) (fun i ↦ W i) χ w))
    rw [h1, DirectSum.coeLinearMap_lof, DirectSum.coeLinearMap_lof]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add (M.ρ yh), ← map_add]

private lemma concat_directSum_prodPadicBlock {k : Type v} (p : ℕ) [Field k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [Group K] [TopologicalSpace K] {M : Rep.{v} k (K × Multiplicative ℤ_[p])}
    (U V : Subrepresentation M.ρ) (hUV : IsCompl U.toSubmodule V.toSubmodule) {s₁ s₂ : ℕ}
    {χ₁ : Fin s₁ → (K →ₜ* kˣ)} {m₁ : Fin s₁ → ℕ} (hm₁ : ∀ i, 1 ≤ m₁ i)
    {χ₂ : Fin s₂ → (K →ₜ* kˣ)} {m₂ : Fin s₂ → ℕ} (hm₂ : ∀ j, 1 ≤ m₂ j)
    (eU : Rep.of U.toRepresentation ≅ directSum fun i ↦ prodPadicBlock k p (χ₁ i) (m₁ i))
    (eV : Rep.of V.toRepresentation ≅ directSum fun j ↦ prodPadicBlock k p (χ₂ j) (m₂ j)) :
    ∃ (s : ℕ) (χ : Fin s → (K →ₜ* kˣ)) (m : Fin s → ℕ), (∀ l, 1 ≤ m l) ∧
      Nonempty (M ≅ directSum fun l ↦ prodPadicBlock k p (χ l) (m l)) := by
  let χ : Fin (s₁ + s₂) → (K →ₜ* kˣ) := fun l ↦ Sum.elim χ₁ χ₂ (finSumFinEquiv.symm l)
  let m : Fin (s₁ + s₂) → ℕ := fun l ↦ Sum.elim m₁ m₂ (finSumFinEquiv.symm l)
  have hm : ∀ l, 1 ≤ m l := fun l ↦ by
    dsimp only [m]
    cases h : finSumFinEquiv.symm l with
    | inl i => exact hm₁ i
    | inr j => exact hm₂ j
  let B : Fin (s₁ + s₂) → Rep.{v} k (K × Multiplicative ℤ_[p]) :=
    fun l ↦ prodPadicBlock k p (χ l) (m l)
  let eSplit : Rep.of (U.toRepresentation.prod V.toRepresentation) ≅ M :=
    Rep.mkIso <| .mk (Submodule.prodEquivOfIsCompl U.toSubmodule V.toSubmodule hUV)
      fun xz ↦ LinearMap.ext fun ⟨u, v⟩ ↦ by
        change (M.ρ xz u.1 + M.ρ xz v.1 : M.V) = M.ρ xz (u.1 + v.1)
        exact (map_add (M.ρ xz) u.1 v.1).symm
  let eProd : Rep.of (U.toRepresentation.prod V.toRepresentation) ≅
      Rep.of ((directSum fun i ↦ prodPadicBlock k p (χ₁ i) (m₁ i)).ρ.prod
        (directSum fun j ↦ prodPadicBlock k p (χ₂ j) (m₂ j)).ρ) :=
    Rep.mkIso <| .mk
      ((Representation.equivOfIso eU).toLinearEquiv.prodCongr
        (Representation.equivOfIso eV).toLinearEquiv)
      fun xz ↦ LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext
        (Rep.hom_comm_apply eU.hom xz u) (Rep.hom_comm_apply eV.hom xz v)
  let eL : ∀ i : Fin s₁, prodPadicBlock k p (χ₁ i) (m₁ i) ≅ B (finSumFinEquiv (Sum.inl i)) :=
    fun i ↦ eqToIso (by simp [B, χ, m])
  let eR : ∀ j : Fin s₂, prodPadicBlock k p (χ₂ j) (m₂ j) ≅ B (finSumFinEquiv (Sum.inr j)) :=
    fun j ↦ eqToIso (by simp [B, χ, m])
  let eCongr : Rep.of ((directSum fun i ↦ prodPadicBlock k p (χ₁ i) (m₁ i)).ρ.prod
      (directSum fun j ↦ prodPadicBlock k p (χ₂ j) (m₂ j)).ρ) ≅
      Rep.of ((directSum fun i ↦ B (finSumFinEquiv (Sum.inl i))).ρ.prod
        (directSum fun j ↦ B (finSumFinEquiv (Sum.inr j))).ρ) :=
    Rep.mkIso <| .mk
      ((Representation.equivOfIso (directSumIsoCongr eL)).toLinearEquiv.prodCongr
        (Representation.equivOfIso (directSumIsoCongr eR)).toLinearEquiv)
      fun xz ↦ LinearMap.ext fun ⟨f₁, f₂⟩ ↦ Prod.ext
        (Rep.hom_comm_apply (directSumIsoCongr eL).hom xz f₁)
        (Rep.hom_comm_apply (directSumIsoCongr eR).hom xz f₂)
  let eSumPi : (((i : Fin s₁) → (B (finSumFinEquiv (Sum.inl i))).V) ×
      ((j : Fin s₂) → (B (finSumFinEquiv (Sum.inr j))).V)) ≃ₗ[k]
      (∀ x : Fin s₁ ⊕ Fin s₂, (B (finSumFinEquiv x)).V) :=
    { toFun := fun p x ↦ match x with | Sum.inl i => p.1 i | Sum.inr j => p.2 j
      invFun := fun f ↦ (fun i ↦ f (Sum.inl i), fun j ↦ f (Sum.inr j))
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ _root_.funext fun x ↦ by rcases x with i | j <;> rfl
      map_add' := fun _ _ ↦ _root_.funext fun x ↦ by rcases x with i | j <;> rfl
      map_smul' := fun _ _ ↦ _root_.funext fun x ↦ by rcases x with i | j <;> rfl }
  let eJoinLin : ((⨁ i : Fin s₁, (B (finSumFinEquiv (Sum.inl i))).V) ×
      (⨁ j : Fin s₂, (B (finSumFinEquiv (Sum.inr j))).V)) ≃ₗ[k] (⨁ l : Fin (s₁ + s₂), (B l).V) :=
    ((DirectSum.linearEquivFunOnFintype k (Fin s₁) _).prodCongr
      (DirectSum.linearEquivFunOnFintype k (Fin s₂) _)).trans
      (eSumPi.trans ((LinearEquiv.piCongrLeft k (fun l ↦ (B l).V) finSumFinEquiv).trans
        (DirectSum.linearEquivFunOnFintype k (Fin (s₁ + s₂)) _).symm))
  let eJoin : Rep.of ((directSum fun i ↦ B (finSumFinEquiv (Sum.inl i))).ρ.prod
      (directSum fun j ↦ B (finSumFinEquiv (Sum.inr j))).ρ) ≅ directSum B :=
    Rep.mkIso <| .mk eJoinLin fun xz ↦ LinearMap.ext fun ⟨f₁, f₂⟩ ↦ by
      let f₁D : ⨁ a : Fin s₁, (B (finSumFinEquiv (Sum.inl a))).V := f₁
      let f₂D : ⨁ b : Fin s₂, (B (finSumFinEquiv (Sum.inr b))).V := f₂
      apply (DirectSum.linearEquivFunOnFintype k (Fin (s₁ + s₂)) (fun l ↦ (B l).V)).injective
      ext l
      obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective l
      change Equiv.piCongrLeft (fun u ↦ (B u).V) finSumFinEquiv
          (eSumPi (fun a ↦ (B (finSumFinEquiv (Sum.inl a))).ρ xz (f₁D a),
                   fun b ↦ (B (finSumFinEquiv (Sum.inr b))).ρ xz (f₂D b))) (finSumFinEquiv x) =
        (B (finSumFinEquiv x)).ρ xz
          (Equiv.piCongrLeft (fun u ↦ (B u).V) finSumFinEquiv
            (eSumPi (fun a ↦ f₁D a, fun b ↦ f₂D b)) (finSumFinEquiv x))
      rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
      rcases x with i | j <;> rfl
  exact ⟨s₁ + s₂, χ, m, hm, ⟨eSplit.symm ≪≫ eProd ≪≫ eCongr ≪≫ eJoin⟩⟩

/-- Every finite-dimensional continuous discrete $k$-representation of
$K \times \mathrm{Multiplicative}\,\mathbb{Z}_p$ decomposes into a finite direct sum
$\bigoplus_{i=1}^s B(\chi_i, m_i)$ with $m_i \ge 1$. -/
theorem exists_directSum_prodPadicBlock (k : Type v) (p : ℕ) [Field k] [IsAlgClosed k]
    [CharP k p] [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    (hK : TopologicalGroup.HasPrimeToPOpenQuotients p K)
    (M : Rep.{v} k (K × Multiplicative ℤ_[p])) (hM : M.IsFinDimContDiscrete) :
    ∃ (s : ℕ) (χ : Fin s → (K →ₜ* kˣ)) (m : Fin s → ℕ), (∀ i, 1 ≤ m i) ∧
      Nonempty (M ≅ directSum fun i ↦ prodPadicBlock k p (χ i) (m i)) := by
  suffices ∀ (n : ℕ) (M : Rep.{v} k (K × Multiplicative ℤ_[p])),
      M.IsFinDimContDiscrete → Module.finrank k M = n →
      ∃ (s : ℕ) (χ : Fin s → (K →ₜ* kˣ)) (m : Fin s → ℕ), (∀ i, 1 ≤ m i) ∧
        Nonempty (M ≅ directSum fun i ↦ prodPadicBlock k p (χ i) (m i)) from
    this (Module.finrank k M) M hM rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M hM hn
    have : Module.Finite k M.V := hM.1
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : Subsingleton M.V := Module.finrank_zero_iff.mp hn
      exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, ⟨Rep.mkIso <| .mk
        { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
          left_inv := fun v ↦ Subsingleton.elim _ v
          right_inv := fun f ↦ Subsingleton.elim _ f
          map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
        fun _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩⟩
    · have hnt : Nontrivial M.V := Module.nontrivial_of_finrank_pos (hn ▸ hn_pos)
      by_cases hSplit : ∃ (U V : Subrepresentation M.ρ),
          IsCompl U.toSubmodule V.toSubmodule ∧ U.toSubmodule ≠ ⊥ ∧ U.toSubmodule ≠ ⊤
      · obtain ⟨U, V, hUV, hUbot, hUtop⟩ := hSplit
        have hVtop : V.toSubmodule ≠ ⊤ := fun ht ↦ hUbot <|
          eq_bot_iff.mpr fun u hu ↦ hUV.inf_eq_bot ▸ ⟨hu, ht ▸ Submodule.mem_top⟩
        have hUdisc : (Rep.of U.toRepresentation).IsFinDimContDiscrete :=
          ⟨inferInstanceAs (Module.Finite k U.toSubmodule), Subgroup.isOpen_mono (fun g hg ↦
            LinearMap.ext fun u ↦ Subtype.ext (LinearMap.congr_fun hg u.1)) hM.2⟩
        have hVdisc : (Rep.of V.toRepresentation).IsFinDimContDiscrete :=
          ⟨inferInstanceAs (Module.Finite k V.toSubmodule), Subgroup.isOpen_mono (fun g hg ↦
            LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun hg v.1)) hM.2⟩
        obtain ⟨_, _, _, hm₁, ⟨eU⟩⟩ :=
          ih _ (hn ▸ Submodule.finrank_lt hUtop) _ hUdisc rfl
        obtain ⟨_, _, _, hm₂, ⟨eV⟩⟩ :=
          ih _ (hn ▸ Submodule.finrank_lt hVtop) _ hVdisc rfl
        exact concat_directSum_prodPadicBlock p U V hUV hm₁ hm₂ eU eV
      · have hex_χ : ∃ χ₀ : K →ₜ* kˣ, (charWeightSubrep χ₀ M).toSubmodule ≠ ⊥ := by
          by_contra! hall
          have htop := iSup_charWeightSubrep_eq_top hK M hM
          simp [hall] at htop
        obtain ⟨χ₀, hχ₀_ne⟩ := hex_χ
        let idxSub : {χ : K →ₜ* kˣ // χ ≠ χ₀} → Submodule k M.V :=
          fun u ↦ (charWeightSubrep u.1 M).toSubmodule
        let RestSub : Subrepresentation M.ρ :=
          { toSubmodule := ⨆ u : {χ : K →ₜ* kˣ // χ ≠ χ₀}, idxSub u
            apply_mem_toSubmodule := fun g v hv ↦
              Submodule.iSup_induction idxSub (motive := fun x ↦ M.ρ g x ∈ _) hv
                (fun u x hx ↦ Submodule.mem_iSup_of_mem u
                  ((charWeightSubrep u.1 M).apply_mem_toSubmodule g hx))
                (by rw [map_zero]; exact Submodule.zero_mem _)
                (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy) }
        have hdisj : Disjoint (charWeightSubrep χ₀ M).toSubmodule RestSub.toSubmodule := by
          have hind := (iSupIndep_def.mp (iSupIndep_charWeightSubrep M)) χ₀
          refine hind.mono_right (iSup_le fun u ↦ ?_)
          exact le_iSup_of_le u.1 (le_iSup_of_le u.2 le_rfl)
        have hcod : Codisjoint (charWeightSubrep χ₀ M).toSubmodule RestSub.toSubmodule := by
          rw [codisjoint_iff, eq_top_iff, ← iSup_charWeightSubrep_eq_top hK M hM]
          refine iSup_le fun χ ↦ ?_
          by_cases h : χ = χ₀
          · subst h; exact le_sup_left
          · exact le_trans (le_iSup idxSub ⟨χ, h⟩) le_sup_right
        have hχ₀_top : (charWeightSubrep χ₀ M).toSubmodule = ⊤ :=
          by_contra fun hntop ↦
            hSplit ⟨charWeightSubrep χ₀ M, RestSub, ⟨hdisj, hcod⟩, hχ₀_ne, hntop⟩
        let MP : Rep.{v} k (Multiplicative ℤ_[p]) :=
          Rep.res (MonoidHom.inr K (Multiplicative ℤ_[p])) M
        have hMP_disc : MP.IsFinDimContDiscrete :=
          ⟨hM.1, hM.2.preimage (continuous_const.prodMk continuous_id)⟩
        obtain ⟨s, m, hm, ⟨eP⟩⟩ := exists_directSum_padicJordan k p MP hMP_disc
        refine ⟨s, fun _ ↦ χ₀, m, hm, ⟨Rep.mkIso <| .mk
          (Representation.equivOfIso eP).toLinearEquiv
            fun ⟨x, z⟩ ↦ LinearMap.ext fun (v : M.V) ↦ ?_⟩⟩
        have hv_mem : v ∈ (charWeightSubrep χ₀ M).toSubmodule := hχ₀_top ▸ Submodule.mem_top
        have hx : M.ρ (x, 1) v = (χ₀ x : k) • v := (mem_charWeightSubrep_iff χ₀ M v).mp hv_mem x
        have hxz : M.ρ (x, z) v = (χ₀ x : k) • MP.ρ z v := by
          have hm_eq : ((x, z) : K × Multiplicative ℤ_[p]) = (1, z) * (x, 1) := by simp
          have happ : M.ρ ((1, z) * (x, 1)) v = M.ρ (1, z) (M.ρ (x, 1) v) := by rw [map_mul]; rfl
          rw [hm_eq, happ, hx, map_smul]; rfl
        have hz_comm := Rep.hom_comm_apply eP.hom z v
        let lhs : ⨁ j : Fin s, (padicJordan k p (m j)).V := eP.hom.hom (M.ρ (x, z) v)
        let rhs_v : ⨁ j : Fin s, (padicJordan k p (m j)).V := eP.hom.hom v
        let rhs_z : ⨁ j : Fin s, (padicJordan k p (m j)).V :=
          (directSum fun j ↦ padicJordan k p (m j)).ρ z (eP.hom.hom v)
        have hlhs : lhs = (χ₀ x : k) • rhs_z := by
          change eP.hom.hom (M.ρ (x, z) v) = _
          rw [hxz, map_smul, hz_comm]; rfl
        refine DFinsupp.ext fun i ↦ ?_
        change lhs i = (χ₀ x : k) • (padicJordan k p (m i)).ρ z (rhs_v i)
        rw [hlhs, DirectSum.smul_apply]; rfl

private lemma exists_fiberPerm_of_directSum_prodPadicBlock (k : Type v) (p : ℕ) [Field k]
    [CharP k p] [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] {s₁ s₂ : ℕ}
    {χ₁ : Fin s₁ → (K →ₜ* kˣ)} {m₁ : Fin s₁ → ℕ}
    {χ₂ : Fin s₂ → (K →ₜ* kˣ)} {m₂ : Fin s₂ → ℕ}
    (hm₁ : ∀ i, 1 ≤ m₁ i) (hm₂ : ∀ j, 1 ≤ m₂ j)
    (e₀ : (directSum fun i ↦ prodPadicBlock k p (χ₁ i) (m₁ i)) ≅
      (directSum fun j ↦ prodPadicBlock k p (χ₂ j) (m₂ j))) (χ₀ : K →ₜ* kˣ) :
    ∃ σ_f : {i : Fin s₁ // χ₁ i = χ₀} ≃ {j : Fin s₂ // χ₂ j = χ₀},
      ∀ u, m₂ (σ_f u).1 = m₁ u.1 := by
  classical
  let DS₁ := directSum fun i ↦ prodPadicBlock k p (χ₁ i) (m₁ i)
  let DS₂ := directSum fun j ↦ prodPadicBlock k p (χ₂ j) (m₂ j)
  let W₁ := charWeightSubrep χ₀ DS₁
  let W₂ := charWeightSubrep χ₀ DS₂
  have hmem_iff : ∀ (s : ℕ) (χs : Fin s → (K →ₜ* kˣ)) (ms : Fin s → ℕ)
      (f : (directSum fun i ↦ prodPadicBlock k p (χs i) (ms i)).V),
      f ∈ charWeightSubrep χ₀ (directSum fun i ↦ prodPadicBlock k p (χs i) (ms i)) ↔
        ∀ i, χs i ≠ χ₀ →
          (by exact f : ⨁ j : Fin s, (padicJordan k p (ms j)).V) i = 0 := by
    intro s χs ms f
    let fD : ⨁ j : Fin s, (padicJordan k p (ms j)).V := f
    rw [mem_charWeightSubrep_iff]
    refine ⟨fun hf i hne ↦ ?_, fun hf x ↦ DFinsupp.ext fun i ↦ ?_⟩
    · obtain ⟨x, hx⟩ : ∃ x : K, χs i x ≠ χ₀ x := by
        by_contra! hall; exact hne (DFunLike.ext _ _ hall)
      have hxi := congrArg (fun g : ⨁ j : Fin s, (padicJordan k p (ms j)).V ↦ g i) (hf x)
      change ((χs i x : k) • (padicJordan k p (ms i)).ρ 1 (fD i)) = (χ₀ x : k) • fD i at hxi
      rw [map_one, one_apply_eq_self] at hxi
      have hsub : ((χs i x : k) - (χ₀ x : k)) • fD i = 0 := by rw [sub_smul, hxi, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h ↦ hx (Units.ext h))
    · by_cases h : χs i = χ₀
      · change (χs i x : k) • (padicJordan k p (ms i)).ρ 1 (fD i) = (χ₀ x : k) • fD i
        rw [h, map_one, one_apply_eq_self]
      · change (χs i x : k) • (padicJordan k p (ms i)).ρ 1 (fD i) = (χ₀ x : k) • fD i
        have hi0 : fD i = 0 := hf i h
        rw [hi0, map_zero, smul_zero, smul_zero]
  have he_W : ∀ f : DS₁.V, f ∈ W₁ ↔ e₀.hom.hom f ∈ W₂ := fun f ↦ by
    simp only [W₁, W₂, mem_charWeightSubrep_iff]
    refine ⟨fun hf x ↦ ?_, fun hf x ↦ ?_⟩
    · have hc := Rep.hom_comm_apply e₀.hom (x, 1) f
      change e₀.hom.hom (DS₁.ρ (x, 1) f) = DS₂.ρ (x, 1) (e₀.hom.hom f) at hc
      rw [← hc, hf x, map_smul]
    · have h := congrArg e₀.inv.hom (hf x)
      have hc := Rep.hom_comm_apply e₀.inv (x, 1) (e₀.hom.hom f)
      change e₀.inv.hom (DS₂.ρ (x, 1) (e₀.hom.hom f)) =
        DS₁.ρ (x, 1) (e₀.inv.hom (e₀.hom.hom f)) at hc
      rw [hc, Rep.inv_hom_apply DS₁ DS₂ e₀, map_smul, Rep.inv_hom_apply DS₁ DS₂ e₀] at h
      exact h
  let eqF₁ := Fintype.equivFin {i : Fin s₁ // χ₁ i = χ₀}
  let eqF₂ := Fintype.equivFin {j : Fin s₂ // χ₂ j = χ₀}
  let fiberEquiv {s : ℕ} (χs : Fin s → (K →ₜ* kˣ)) (ms : Fin s → ℕ)
      (eqF : {i : Fin s // χs i = χ₀} ≃ Fin (Fintype.card {i : Fin s // χs i = χ₀})) :
      Rep.res (MonoidHom.inr K (Multiplicative ℤ_[p]))
        (Rep.of (charWeightSubrep χ₀
          (directSum fun i ↦ prodPadicBlock k p (χs i) (ms i))).toRepresentation) ≅
        directSum (fun a ↦ padicJordan k p (ms (eqF.symm a).1)) :=
    Rep.mkIso <| .mk
      { toFun := fun w ↦
          let wD : ⨁ i : Fin s, (padicJordan k p (ms i)).V := w.1
          DFinsupp.equivFunOnFintype.symm fun a ↦ wD (eqF.symm a).1
        invFun := fun g ↦
          let gD : ⨁ a, (padicJordan k p (ms (eqF.symm a).1)).V := g
          ⟨DFinsupp.equivFunOnFintype.symm fun i : Fin s ↦
            if h : χs i = χ₀ then
              cast (congrArg (fun u : Fin s ↦ (padicJordan k p (ms u)).V)
                (congrArg Subtype.val (eqF.symm_apply_apply ⟨i, h⟩))) (gD (eqF ⟨i, h⟩))
            else 0,
            (hmem_iff s χs ms _).mpr fun i hne ↦ by
              change (if h : χs i = χ₀ then _ else (0 : (padicJordan k p (ms i)).V)) = 0
              simp [hne]⟩
        left_inv := fun w ↦ Subtype.ext <| DFinsupp.ext fun i ↦ by
          let wD : ⨁ k' : Fin s, (padicJordan k p (ms k')).V := w.1
          change (if h : χs i = χ₀ then cast _ (wD (eqF.symm (eqF ⟨i, h⟩)).1) else 0) = wD i
          by_cases h : χs i = χ₀
          · simp only [h, ↓reduceDIte]
            have heq : (eqF.symm (eqF ⟨i, h⟩)).1 = i :=
              congrArg Subtype.val (eqF.symm_apply_apply ⟨i, h⟩)
            exact cast_eq_iff_heq.mpr (congr_arg_heq (fun u : Fin s ↦ wD u) heq)
          · have hi0 : wD i = 0 := (hmem_iff s χs ms w.1).mp w.2 i h
            simp [h, hi0]
        right_inv := fun g ↦ DFinsupp.ext fun a ↦ by
          let gD : ⨁ b, (padicJordan k p (ms (eqF.symm b).1)).V := g
          have ha : χs (eqF.symm a).1 = χ₀ := (eqF.symm a).2
          change (if h : χs (eqF.symm a).1 = χ₀ then cast _ (gD (eqF ⟨(eqF.symm a).1, h⟩)) else 0) =
            gD a
          simp only [ha, ↓reduceDIte]
          have heq_a : eqF ⟨(eqF.symm a).1, ha⟩ = a := eqF.apply_symm_apply a
          exact cast_eq_iff_heq.mpr (congr_arg_heq (fun b ↦ gD b) heq_a)
        map_add' := fun _ _ ↦ DFinsupp.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ DFinsupp.ext fun _ ↦ rfl }
      fun z ↦ LinearMap.ext fun w ↦ DFinsupp.ext fun a ↦ by
        let wD : ⨁ i : Fin s, (padicJordan k p (ms i)).V := w.1
        change ((χs (eqF.symm a).1 1 : k) •
          (padicJordan k p (ms (eqF.symm a).1)).ρ z (wD (eqF.symm a).1)) =
          (padicJordan k p (ms (eqF.symm a).1)).ρ z (wD (eqF.symm a).1)
        rw [map_one, Units.val_one, one_smul]
  let eW_p : Rep.res (MonoidHom.inr K (Multiplicative ℤ_[p])) (Rep.of W₁.toRepresentation) ≅
      Rep.res (MonoidHom.inr K (Multiplicative ℤ_[p])) (Rep.of W₂.toRepresentation) :=
    Rep.mkIso <| .mk
      { toFun := fun w ↦ ⟨e₀.hom.hom w.1, (he_W w.1).mp w.2⟩
        invFun := fun w ↦ ⟨e₀.inv.hom w.1,
          (he_W _).mpr (by rw [Rep.hom_inv_apply DS₁ DS₂ e₀]; exact w.2)⟩
        left_inv := fun w ↦ Subtype.ext (Rep.inv_hom_apply DS₁ DS₂ e₀ w.1)
        right_inv := fun w ↦ Subtype.ext (Rep.hom_inv_apply DS₁ DS₂ e₀ w.1)
        map_add' := fun x y ↦ Subtype.ext (map_add e₀.hom.hom x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul e₀.hom.hom c x.1) }
      fun z ↦ LinearMap.ext fun w ↦ Subtype.ext (Rep.hom_comm_apply e₀.hom (1, z) w.1)
  obtain ⟨τ, hτ⟩ := exists_perm_of_directSum_padicJordan k p
    (fun a ↦ hm₁ (eqF₁.symm a).1) (fun b ↦ hm₂ (eqF₂.symm b).1)
    ⟨(fiberEquiv χ₁ m₁ eqF₁).symm ≪≫ eW_p ≪≫ fiberEquiv χ₂ m₂ eqF₂⟩
  exact ⟨eqF₁.trans (τ.trans eqF₂.symm), fun u ↦ by simpa [Equiv.trans_apply] using hτ (eqF₁ u)⟩

/-- Krull--Schmidt permutation uniqueness for finite direct sums $\bigoplus_i B(\chi_i, m_i)$
($m_i \ge 1$) on $K \times \mathrm{Multiplicative}\,\mathbb{Z}_p$. -/
theorem exists_perm_of_directSum_prodPadicBlock (k : Type v) (p : ℕ) [Field k] [CharP k p]
    [Fact p.Prime] [TopologicalSpace k] [DiscreteTopology k]
    {K : Type u} [CommGroup K] [TopologicalSpace K] {s₁ s₂ : ℕ}
    {χ₁ : Fin s₁ → (K →ₜ* kˣ)} {m₁ : Fin s₁ → ℕ}
    {χ₂ : Fin s₂ → (K →ₜ* kˣ)} {m₂ : Fin s₂ → ℕ}
    (hm₁ : ∀ i, 1 ≤ m₁ i) (hm₂ : ∀ j, 1 ≤ m₂ j)
    (he : Nonempty ((directSum fun i ↦ prodPadicBlock k p (χ₁ i) (m₁ i)) ≅
      (directSum fun j ↦ prodPadicBlock k p (χ₂ j) (m₂ j)))) :
    ∃ σ : Fin s₁ ≃ Fin s₂, ∀ i, χ₂ (σ i) = χ₁ i ∧ m₂ (σ i) = m₁ i := by
  obtain ⟨e₀⟩ := he
  choose σ_f hσ_f using exists_fiberPerm_of_directSum_prodPadicBlock k p hm₁ hm₂ e₀
  exact ⟨(Equiv.sigmaFiberEquiv χ₁).symm.trans
      ((Equiv.sigmaCongrRight σ_f).trans (Equiv.sigmaFiberEquiv χ₂)),
    fun i ↦ ⟨(σ_f (χ₁ i) ⟨i, rfl⟩).2, hσ_f (χ₁ i) ⟨i, rfl⟩⟩⟩

end WeightDecomposition

end Rep
