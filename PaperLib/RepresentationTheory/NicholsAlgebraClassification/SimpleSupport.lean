module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.WeylReflection

/-!
# Simplicity of Generating-Support Yetter–Drinfeld Modules over Finite Nonabelian Simple Groups

This file completes the proof of the Heckenberger–Schneider simplicity theorem
(Heckenberger–Schneider, *Proc. London Math. Soc.* (3) 101 (2010), 623–654, Corollary 8.3):
over a characteristic-zero field `K` and a finite nonabelian simple group `G`, every
finite-dimensional nontrivial Yetter–Drinfeld module `V` with finite-dimensional Nichols algebra
`ℬ(V)` is simple (`IsSimpleYDModule K G V`).

## Main results

1. **`ydDegSpace_eq_bot_of_finrank_le`** and **`finrank_eq_sum_finrank_ydBidegSpace`**:
   uniform degree cutoff `D = finrank K ℬ(V)` and Hilbert-series dimension decomposition.
2. **`ydSwapNicholsEquiv`** and **`finrank_ydBidegSpace_swap`**:
   swapping the factors of `M₁ × M₂` transposes the bidegrees `(p, q) ↦ (q, p)`.
3. **`not_finite_ydNicholsAlgebra_prod`**:
   no nontrivial pair `(M₁, M₂)` over a finite nonabelian simple group `G` has finite-dimensional
   Nichols algebra `ℬ(M₁ × M₂)`. Proof by minimal-dimension descent: the Weyl reflection
   `ℬ(M₁* × W_m)` with `m ≥ 2` (from `exists_ydAdTwo_ne_zero`) preserves `dim = D` and strictly
   increases the bidegree first-moment difference `v - u` by at least `2` after swapping factors,
   contradicting `v ≤ D^2`.
4. **`isSimpleYDModule_of_finite_nichols_of_isSimpleGroup`**:
   Maschke splitting (`exists_isCompl_ydSubmodule`) + universe transport to `Fin d → K` reduces
   reducible `V : Type w` to `not_finite_ydNicholsAlgebra_prod`.
-/

public section

open scoped Quandles TensorProduct
open TauCeti.Comodule (weightSpace weightProj)

namespace NicholsAlgebra

open scoped YDNichols

/-! ### 1. Degree Cutoff and Bidegree Dimension Decomposition -/

private theorem finrank_submodule_eq_zero_of_eq_bot {K M : Type*} [Field K]
    [AddCommMonoid M] [Module K M] {S : Submodule K M} (h : S = ⊥) :
    Module.finrank K S = 0 := by
  let _ : Subsingleton S := ⟨fun a b ↦ Subtype.ext (by
    have ha : (a : M) ∈ (⊥ : Submodule K M) := h ▸ a.2
    have hb : (b : M) ∈ (⊥ : Submodule K M) := h ▸ b.2
    rw [Submodule.mem_bot] at ha hb; rw [ha, hb])⟩
  exact Module.finrank_zero_of_subsingleton

section DegreeCutoff

variable {K G V M₁ M₂ : Type*} [Field K] [Group G]
variable [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
variable [IsScalarTower K (MonoidAlgebra K G) V]
variable [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]

theorem ydNichols_one_ne_zero : (1 : YDNicholsAlgebra K G V) ≠ 0 := fun h ↦
  one_ne_zero (α := K) (by simpa using congrArg (ydCounit K G V) h)

theorem ydDegSpace_eq_bot_of_le_of_eq_bot {k : ℕ} (hk : ydDegSpace K G V k = ⊥) :
    ∀ n : ℕ, k ≤ n → ydDegSpace K G V n = ⊥ := by
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    have h1 : (1 : YDNicholsAlgebra K G V) ∈ ydDegSpace K G V 0 := one_mem_ydDegSpace
    rw [hk, Submodule.mem_bot] at h1
    exact ydNichols_one_ne_zero h1
  let S : Submodule K (YDNicholsAlgebra K G V) :=
    Submodule.span K {x | ∃ j < k, x ∈ ydDegSpace K G V j}
  have h1S : (1 : YDNicholsAlgebra K G V) ∈ S :=
    Submodule.subset_span ⟨0, hkpos, one_mem_ydDegSpace⟩
  have hmul_gen : ∀ (v : V) {a : YDNicholsAlgebra K G V}, a ∈ S → ydι K G V v * a ∈ S :=
    fun v a ha ↦ by
      refine Submodule.span_induction ?_ (by rw [mul_zero]; exact S.zero_mem)
        (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact S.add_mem hx hy)
        (fun c _ _ hx ↦ by rw [mul_smul_comm]; exact S.smul_mem c hx) ha
      rintro x ⟨j, hj, hxj⟩
      have hmem : ydι K G V v * x ∈ ydDegSpace K G V (1 + j) :=
        mul_mem_ydDegSpace (ydι_mem_ydDegSpace v) hxj
      by_cases hlt : 1 + j < k
      · exact Submodule.subset_span ⟨1 + j, hlt, hmem⟩
      · have heq : 1 + j = k := by omega
        rw [heq, hk, Submodule.mem_bot] at hmem
        rw [hmem]; exact S.zero_mem
  have hS_top : ∀ b : YDNicholsAlgebra K G V, b ∈ S := fun b ↦ by
    let M : Subalgebra K (YDNicholsAlgebra K G V) :=
      { carrier := {x | ∀ a ∈ S, x * a ∈ S}
        mul_mem' := fun hx hy a ha ↦ by rw [mul_assoc]; exact hx _ (hy a ha)
        one_mem' := fun a ha ↦ by rwa [one_mul]
        add_mem' := fun hx hy a ha ↦ by rw [add_mul]; exact S.add_mem (hx a ha) (hy a ha)
        zero_mem' := fun _ _ ↦ by rw [zero_mul]; exact S.zero_mem
        algebraMap_mem' := fun c a ha ↦ by
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact S.smul_mem c ha }
    have hbM : b ∈ M := by
      obtain ⟨w, rfl⟩ := ydMk_surjective b
      induction w using TensorAlgebra.induction with
      | algebraMap c => rw [AlgHom.commutes]; exact M.algebraMap_mem c
      | ι v => rw [ydMk_ι]; exact fun a ha ↦ hmul_gen v ha
      | mul _ _ hx hy => rw [map_mul]; exact M.mul_mem hx hy
      | add _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
    simpa using hbM 1 h1S
  intro n hkn
  rw [eq_bot_iff]
  intro b hbn
  rw [Submodule.mem_bot, ← ydDegProj_of_mem hbn]
  refine Submodule.span_induction ?_ (map_zero _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun c _ _ hx ↦ by rw [map_smul, hx, smul_zero]) (hS_top b)
  rintro x ⟨j, hj, hxj⟩
  exact ydDegProj_of_mem_of_ne (by omega) hxj

theorem ydDegSpace_eq_bot_of_finrank_le [Module.Finite K (YDNicholsAlgebra K G V)] {n : ℕ}
    (hn : Module.finrank K (YDNicholsAlgebra K G V) ≤ n) :
    ydDegSpace K G V n = ⊥ := by
  set D := Module.finrank K (YDNicholsAlgebra K G V)
  suffices hD : ydDegSpace K G V D = ⊥ from ydDegSpace_eq_bot_of_le_of_eq_bot hD n hn
  by_contra hne
  have hall : ∀ i : Fin (D + 1), ydDegSpace K G V i.1 ≠ ⊥ := fun i hi ↦
    hne (ydDegSpace_eq_bot_of_le_of_eq_bot hi D (Nat.le_of_lt_succ i.2))
  choose v hv hv0 using fun i : Fin (D + 1) ↦ Submodule.exists_mem_ne_zero_of_ne_bot (hall i)
  have hli : LinearIndependent K v := fun l₁ l₂ hl ↦ by
    have hside : ∀ (i : Fin (D + 1)) (l : Fin (D + 1) →₀ K),
        ydDegProj K G V i.1 (Finsupp.linearCombination K v l) = l i • v i := fun i l ↦ by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      by_cases hi : i ∈ l.support
      · rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          rw [map_smul, ydDegProj_of_mem_of_ne (fun h ↦ hji (Fin.ext h.symm)) (hv j),
            smul_zero]) (fun h ↦ absurd hi h), map_smul, ydDegProj_of_mem (hv i)]
      · rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [map_smul, ydDegProj_of_mem_of_ne (fun h ↦ hi (by rwa [Fin.ext h])) (hv j),
            smul_zero]
    ext i
    have hproj := congrArg (ydDegProj K G V i.1) hl
    rw [hside, hside] at hproj
    have h0 : (l₁ i + -l₂ i) • v i = 0 := by
      rw [add_smul, hproj, ← add_smul, add_neg_cancel, zero_smul]
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact (smul_eq_zero.mp h0).resolve_right (hv0 i))
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

theorem ydBidegSpace_eq_bot_of_finrank_le
    [Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))] {p q : ℕ}
    (hpq : Module.finrank K (YDNicholsAlgebra K G (M₁ × M₂)) ≤ p + q) :
    ydBidegSpace K G M₁ M₂ p q = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hbot := ydDegSpace_eq_bot_of_finrank_le (K := K) (G := G) (V := M₁ × M₂) hpq
  exact (eq_bot_iff.mp hbot) (ydBidegSpace_le_ydDegSpace p q hx)

theorem finrank_eq_sum_finrank_ydDegSpace [Module.Finite K (YDNicholsAlgebra K G V)] {N : ℕ}
    (hN : ∀ n : ℕ, N ≤ n → ydDegSpace K G V n = ⊥) :
    Module.finrank K (YDNicholsAlgebra K G V) =
      ∑ n ∈ Finset.range N, Module.finrank K (ydDegSpace K G V n) := by
  let e : YDNicholsAlgebra K G V ≃ₗ[K] ((i : Fin N) → ydDegSpace K G V i.1) :=
    { toFun := fun x i ↦ ⟨ydDegProj K G V i.1 x, ydDegProj_mem_ydDegSpace i.1 x⟩
      invFun := fun f ↦ ∑ i : Fin N, (f i).1
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun x ↦ by
        obtain ⟨s, hs0, hsum⟩ := exists_finset_sum_ydDegProj x
        dsimp only
        rw [Fin.sum_univ_eq_sum_range (fun n ↦ ydDegProj K G V n x)]
        conv_rhs => rw [hsum]
        have hsub : ∀ n ∈ s ∪ Finset.range N, n ∉ s → ydDegProj K G V n x = 0 :=
          fun n _ hn ↦ hs0 n hn
        have hsub2 : ∀ n ∈ s ∪ Finset.range N, n ∉ Finset.range N → ydDegProj K G V n x = 0 :=
          fun n _ hn ↦ by
            have hmem := ydDegProj_mem_ydDegSpace n x
            rw [hN n (by simpa [Finset.mem_range] using hn), Submodule.mem_bot] at hmem
            exact hmem
        rw [Finset.sum_subset Finset.subset_union_right hsub2,
          ← Finset.sum_subset Finset.subset_union_left hsub]
      right_inv := fun f ↦ funext fun j ↦ Subtype.ext (by
        dsimp only
        rw [map_sum, Finset.sum_eq_single j]
        · exact ydDegProj_of_mem (f j).2
        · intro i _ hij
          exact ydDegProj_of_mem_of_ne (fun h ↦ hij (Fin.ext h.symm)) (f i).2
        · intro hj; exact absurd (Finset.mem_univ j) hj) }
  let _ : ∀ i : Fin N, Module.Finite K (ydDegSpace K G V i.1) := fun i ↦
    Module.Finite.of_surjective
      (LinearMap.codRestrict (ydDegSpace K G V i.1) (ydDegProj K G V i.1)
        (ydDegProj_mem_ydDegSpace i.1))
      (fun x ↦ ⟨x.1, Subtype.ext (ydDegProj_of_mem x.2)⟩)
  let _ : ∀ i : Fin N, Module.Free K (ydDegSpace K G V i.1) := fun i ↦ by
    let _ : AddCommGroup (ydDegSpace K G V i.1) := Module.addCommMonoidToAddCommGroup K
    exact Module.Free.of_divisionRing K _
  rw [e.finrank_eq, Module.finrank_pi_fintype,
    Fin.sum_univ_eq_sum_range (fun n ↦ Module.finrank K (ydDegSpace K G V n))]

theorem finrank_eq_sum_finrank_ydBidegSpace
    [Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))] {N : ℕ}
    (hN : ∀ p q : ℕ, N ≤ p ∨ N ≤ q → ydBidegSpace K G M₁ M₂ p q = ⊥) :
    Module.finrank K (YDNicholsAlgebra K G (M₁ × M₂)) =
      ∑ q ∈ Finset.range N, ∑ p ∈ Finset.range N,
        Module.finrank K (ydBidegSpace K G M₁ M₂ p q) := by
  let e : YDNicholsAlgebra K G (M₁ × M₂) ≃ₗ[K]
      ((qp : Fin N × Fin N) → ydBidegSpace K G M₁ M₂ qp.2.1 qp.1.1) :=
    { toFun := fun x qp ↦ ⟨ydBidegProj K G M₁ M₂ qp.2.1 qp.1.1 x, ydBidegProj_mem _ _ x⟩
      invFun := fun f ↦ ∑ qp : Fin N × Fin N, (f qp).1
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun x ↦ by
        obtain ⟨s, hs0, hsum⟩ := exists_finset_sum_ydBidegProj x
        let box : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
        have hbox : (∑ qp : Fin N × Fin N, ydBidegProj K G M₁ M₂ qp.2.1 qp.1.1 x) =
            ∑ pq ∈ box, ydBidegProj K G M₁ M₂ pq.1 pq.2 x := by
          rw [Fintype.sum_prod_type, Finset.sum_product_right,
            Fin.sum_univ_eq_sum_range (fun q ↦ ∑ p : Fin N, ydBidegProj K G M₁ M₂ p.1 q x)]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          exact Fin.sum_univ_eq_sum_range (fun p ↦ ydBidegProj K G M₁ M₂ p q x) N
        dsimp only
        rw [hbox]
        conv_rhs => rw [hsum]
        have h1 : ∀ pq ∈ s ∪ box, pq ∉ s → ydBidegProj K G M₁ M₂ pq.1 pq.2 x = 0 :=
          fun pq _ hpq ↦ hs0 pq hpq
        have h2 : ∀ pq ∈ s ∪ box, pq ∉ box → ydBidegProj K G M₁ M₂ pq.1 pq.2 x = 0 :=
          fun pq _ hpq ↦ by
            have hge : N ≤ pq.1 ∨ N ≤ pq.2 := by
              simp only [box, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hpq
              exact hpq
            have hmem := ydBidegProj_mem pq.1 pq.2 x
            rw [hN pq.1 pq.2 hge, Submodule.mem_bot] at hmem
            exact hmem
        rw [Finset.sum_subset Finset.subset_union_right h2,
          ← Finset.sum_subset Finset.subset_union_left h1]
      right_inv := fun f ↦ funext fun qp₀ ↦ Subtype.ext (by
        dsimp only
        rw [map_sum, Finset.sum_eq_single qp₀]
        · exact ydBidegProj_of_mem (f qp₀).2
        · intro qp _ hne
          refine ydBidegProj_of_mem_of_ne (fun h ↦ hne ?_) (f qp).2
          exact Prod.ext (Fin.ext (congrArg Prod.snd h).symm) (Fin.ext (congrArg Prod.fst h).symm)
        · intro h; exact absurd (Finset.mem_univ qp₀) h) }
  let _ : ∀ qp : Fin N × Fin N, Module.Finite K (ydBidegSpace K G M₁ M₂ qp.2.1 qp.1.1) :=
    fun qp ↦ Module.Finite.of_surjective
      (LinearMap.codRestrict (ydBidegSpace K G M₁ M₂ qp.2.1 qp.1.1)
        (ydBidegProj K G M₁ M₂ qp.2.1 qp.1.1) (ydBidegProj_mem qp.2.1 qp.1.1))
      (fun x ↦ ⟨x.1, Subtype.ext (ydBidegProj_of_mem x.2)⟩)
  let _ : ∀ qp : Fin N × Fin N, Module.Free K (ydBidegSpace K G M₁ M₂ qp.2.1 qp.1.1) :=
    fun qp ↦ by
      let _ : AddCommGroup (ydBidegSpace K G M₁ M₂ qp.2.1 qp.1.1) :=
        Module.addCommMonoidToAddCommGroup K
      exact Module.Free.of_divisionRing K _
  rw [e.finrank_eq, Module.finrank_pi_fintype, Fintype.sum_prod_type,
    Fin.sum_univ_eq_sum_range
      (fun q ↦ ∑ p : Fin N, Module.finrank K (ydBidegSpace K G M₁ M₂ p.1 q))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact Fin.sum_univ_eq_sum_range (fun p ↦ Module.finrank K (ydBidegSpace K G M₁ M₂ p q)) N

end DegreeCutoff

/-! ### 2. Factor Swap Equivalence -/

section FactorSwap

variable {K G M₁ M₂ : Type*} [Field K] [Group G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]

private theorem isBraidedLinearMap_prodComm :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₁ × M₂)
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₂ × M₁)
    IsBraidedLinearMap K (LinearEquiv.prodComm K M₁ M₂).toLinearMap := by
  refine isBraidedLinearMap_of_ydHom (LinearEquiv.prodComm K M₁ M₂).toLinearMap
    (fun g x ↦ rfl) (fun g x hx ↦ ?_)
  rw [mem_weightSpace_prod_iff] at hx ⊢
  exact ⟨hx.2, hx.1⟩

variable (K G M₁ M₂) in
/-- Braided algebra equivalence `ℬ(M₁ × M₂) ≃ₐ[K] ℬ(M₂ × M₁)` swapping the two factors. -/
noncomputable def ydSwapNicholsEquiv :
    YDNicholsAlgebra K G (M₁ × M₂) ≃ₐ[K] YDNicholsAlgebra K G (M₂ × M₁) :=
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₁ × M₂)
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₂ × M₁)
  BraidedNicholsAlgebra.mapEquiv (LinearEquiv.prodComm K M₁ M₂) isBraidedLinearMap_prodComm

@[simp] theorem ydSwapNicholsEquiv_ydι (v : M₁ × M₂) :
    ydSwapNicholsEquiv K G M₁ M₂ (ydι K G (M₁ × M₂) v) = ydι K G (M₂ × M₁) (v.2, v.1) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₁ × M₂)
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (M₂ × M₁)
  exact BraidedNicholsAlgebra.map_ι (isBraidedLinearMap_prodComm (K := K) (G := G)) v

theorem ydSwapNicholsEquiv_ydBidegProj (p q : ℕ) (x : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydSwapNicholsEquiv K G M₁ M₂ (ydBidegProj K G M₁ M₂ p q x) =
      ydBidegProj K G M₂ M₁ q p (ydSwapNicholsEquiv K G M₁ M₂ x) := by
  let Φ := ydSwapNicholsEquiv K G M₁ M₂
  let A : Subalgebra K (YDNicholsAlgebra K G (M₁ × M₂)) :=
    { carrier := {a | ∀ p q : ℕ,
        Φ (ydBidegProj K G M₁ M₂ p q a) = ydBidegProj K G M₂ M₁ q p (Φ a)}
      one_mem' := fun p q ↦ by
        by_cases h : (p, q) = (0, 0)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rw [ydBidegProj_of_mem one_mem_ydBidegSpace, map_one,
            ydBidegProj_of_mem one_mem_ydBidegSpace]
        · have h' : (q, p) ≠ (0, 0) := fun hqp ↦ h (Prod.ext (congrArg Prod.snd hqp)
            (congrArg Prod.fst hqp))
          rw [ydBidegProj_of_mem_of_ne h one_mem_ydBidegSpace, map_zero, map_one,
            ydBidegProj_of_mem_of_ne h' one_mem_ydBidegSpace]
      add_mem' := fun hx hy p q ↦ by rw [map_add, map_add, map_add, map_add, hx, hy]
      zero_mem' := fun p q ↦ by rw [map_zero, map_zero, map_zero]
      algebraMap_mem' := fun c p q ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_smul]
        congr 1
        by_cases h : (p, q) = (0, 0)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rw [ydBidegProj_of_mem one_mem_ydBidegSpace, map_one,
            ydBidegProj_of_mem one_mem_ydBidegSpace]
        · have h' : (q, p) ≠ (0, 0) := fun hqp ↦ h (Prod.ext (congrArg Prod.snd hqp)
            (congrArg Prod.fst hqp))
          rw [ydBidegProj_of_mem_of_ne h one_mem_ydBidegSpace, map_zero, map_one,
            ydBidegProj_of_mem_of_ne h' one_mem_ydBidegSpace]
      mul_mem' := fun {a b} ha hb p q ↦ by
        obtain ⟨sa, _, hsa⟩ := exists_finset_sum_ydBidegProj a
        obtain ⟨sb, _, hsb⟩ := exists_finset_sum_ydBidegProj b
        have hab : a * b = ∑ x₁ ∈ sa, ∑ x₂ ∈ sb,
            ydBidegProj K G M₁ M₂ x₁.1 x₁.2 a * ydBidegProj K G M₁ M₂ x₂.1 x₂.2 b := by
          conv_lhs => rw [hsa, yd_sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          conv_lhs => rw [hsb, yd_mul_sum]
        rw [hab, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        have hm₁ := mul_mem_ydBidegSpace (ydBidegProj_mem x₁.1 x₁.2 a) (ydBidegProj_mem x₂.1 x₂.2 b)
        have hm₂ : Φ (ydBidegProj K G M₁ M₂ x₁.1 x₁.2 a * ydBidegProj K G M₁ M₂ x₂.1 x₂.2 b) ∈
            ydBidegSpace K G M₂ M₁ (x₁.2 + x₂.2) (x₁.1 + x₂.1) := by
          rw [map_mul, ha, hb]
          exact mul_mem_ydBidegSpace (ydBidegProj_mem _ _ _) (ydBidegProj_mem _ _ _)
        by_cases hdeg : (p, q) = (x₁.1 + x₂.1, x₁.2 + x₂.2)
        · obtain ⟨hp, hq⟩ := Prod.mk.inj hdeg
          rw [hp, hq, ydBidegProj_of_mem hm₁, ydBidegProj_of_mem hm₂]
        · have hdeg' : (q, p) ≠ (x₁.2 + x₂.2, x₁.1 + x₂.1) := fun h' ↦ hdeg
            (Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h'))
          rw [ydBidegProj_of_mem_of_ne hdeg hm₁, map_zero, ydBidegProj_of_mem_of_ne hdeg' hm₂] }
  have hxA : x ∈ A := by
    obtain ⟨w, rfl⟩ := ydMk_surjective x
    induction w using TensorAlgebra.induction with
    | algebraMap c => rw [AlgHom.commutes]; exact A.algebraMap_mem c
    | mul _ _ ha hb => rw [map_mul]; exact A.mul_mem ha hb
    | add _ _ ha hb => rw [map_add]; exact A.add_mem ha hb
    | ι v =>
      rw [ydMk_ι]
      intro p q
      have hsplit : v = (v.1, (0 : M₂)) + ((0 : M₁), v.2) := by ext <;> simp
      rw [hsplit, map_add, map_add, map_add, map_add, map_add]
      congr 1
      · have h1 := ydι_inl_mem_ydBidegSpace (K := K) (G := G) (M₂ := M₂) v.1
        have h2 : Φ (ydι K G (M₁ × M₂) (v.1, 0)) ∈ ydBidegSpace K G M₂ M₁ 0 1 := by
          dsimp only [Φ]; rw [ydSwapNicholsEquiv_ydι]; exact ydι_inr_mem_ydBidegSpace v.1
        by_cases h : (p, q) = (1, 0)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rw [ydBidegProj_of_mem h1, ydBidegProj_of_mem h2]
        · have h' : (q, p) ≠ (0, 1) := fun hqp ↦ h
            (Prod.ext (congrArg Prod.snd hqp) (congrArg Prod.fst hqp))
          rw [ydBidegProj_of_mem_of_ne h h1, map_zero, ydBidegProj_of_mem_of_ne h' h2]
      · have h1 := ydι_inr_mem_ydBidegSpace (K := K) (G := G) (M₁ := M₁) v.2
        have h2 : Φ (ydι K G (M₁ × M₂) (0, v.2)) ∈ ydBidegSpace K G M₂ M₁ 1 0 := by
          dsimp only [Φ]; rw [ydSwapNicholsEquiv_ydι]; exact ydι_inl_mem_ydBidegSpace v.2
        by_cases h : (p, q) = (0, 1)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rw [ydBidegProj_of_mem h1, ydBidegProj_of_mem h2]
        · have h' : (q, p) ≠ (1, 0) := fun hqp ↦ h
            (Prod.ext (congrArg Prod.snd hqp) (congrArg Prod.fst hqp))
          rw [ydBidegProj_of_mem_of_ne h h1, map_zero, ydBidegProj_of_mem_of_ne h' h2]
  exact hxA p q

theorem ydSwapNicholsEquiv_mem_ydBidegSpace {p q : ℕ} {x : YDNicholsAlgebra K G (M₁ × M₂)}
    (hx : x ∈ ydBidegSpace K G M₁ M₂ p q) :
    ydSwapNicholsEquiv K G M₁ M₂ x ∈ ydBidegSpace K G M₂ M₁ q p := by
  rw [← ydBidegProj_of_mem hx, ydSwapNicholsEquiv_ydBidegProj]
  exact ydBidegProj_mem q p _

theorem finrank_ydBidegSpace_swap (p q : ℕ) :
    Module.finrank K (ydBidegSpace K G M₁ M₂ p q) =
      Module.finrank K (ydBidegSpace K G M₂ M₁ q p) := by
  have hsymm : ∀ y : YDNicholsAlgebra K G (M₂ × M₁),
      (ydSwapNicholsEquiv K G M₁ M₂).symm y = ydSwapNicholsEquiv K G M₂ M₁ y := fun y ↦ by
    apply (ydSwapNicholsEquiv K G M₁ M₂).injective
    rw [AlgEquiv.apply_symm_apply]
    obtain ⟨w, rfl⟩ := ydMk_surjective y
    induction w using TensorAlgebra.induction with
    | algebraMap c => rw [AlgHom.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
    | ι v => rw [ydMk_ι, ydSwapNicholsEquiv_ydι, ydSwapNicholsEquiv_ydι]
    | mul _ _ ha hb => rw [map_mul, map_mul, map_mul, ← ha, ← hb]
    | add _ _ ha hb => rw [map_add, map_add, map_add, ← ha, ← hb]
  let e : ydBidegSpace K G M₁ M₂ p q ≃ₗ[K] ydBidegSpace K G M₂ M₁ q p :=
    { toFun := fun x ↦ ⟨ydSwapNicholsEquiv K G M₁ M₂ x.1, ydSwapNicholsEquiv_mem_ydBidegSpace x.2⟩
      invFun := fun y ↦ ⟨ydSwapNicholsEquiv K G M₂ M₁ y.1, ydSwapNicholsEquiv_mem_ydBidegSpace y.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (ydSwapNicholsEquiv K G M₁ M₂) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (ydSwapNicholsEquiv K G M₁ M₂) _ _)
      left_inv := fun x ↦ Subtype.ext (by
        dsimp only; rw [← hsymm]; exact (ydSwapNicholsEquiv K G M₁ M₂).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (by
        dsimp only; rw [← hsymm]; exact (ydSwapNicholsEquiv K G M₁ M₂).apply_symm_apply y.1) }
  exact e.finrank_eq

theorem finrank_ydNicholsAlgebra_swap :
    Module.finrank K (YDNicholsAlgebra K G (M₁ × M₂)) =
      Module.finrank K (YDNicholsAlgebra K G (M₂ × M₁)) :=
  (ydSwapNicholsEquiv K G M₁ M₂).toLinearEquiv.finrank_eq

end FactorSwap

/-! ### 3. First-Moment Reflection Inequality -/

section FirstMomentReflection

private theorem sum_shift_eq {D P c : ℕ} (hP : c + D ≤ P) {f : ℕ → ℕ}
    (hf : ∀ j : ℕ, D ≤ j → f j = 0) :
    ∑ p ∈ (Finset.range P).filter (fun p ↦ c ≤ p), f (p - c) =
      ∑ j ∈ Finset.range D, f j := by
  have hsub : ∑ p ∈ (Finset.range P).filter (fun p ↦ c ≤ p), f (p - c) =
      ∑ p ∈ (Finset.range (c + D)).filter (fun p ↦ c ≤ p), f (p - c) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.range_mono hP))
      fun p hp hp' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hp hp'
    exact hf (p - c) (by omega)
  rw [hsub]
  refine Finset.sum_nbij' (fun p ↦ p - c) (fun j ↦ j + c) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
  · intro p hp
    simp only [Finset.mem_filter] at hp; omega
  · intro j _; exact Nat.add_sub_cancel j c
  · intro _ _; rfl

private theorem sum_mul_shift_eq {D P c : ℕ} (hP : c + D ≤ P) {f : ℕ → ℕ}
    (hf : ∀ j : ℕ, D ≤ j → f j = 0) :
    ∑ p ∈ (Finset.range P).filter (fun p ↦ c ≤ p), p * f (p - c) =
      c * (∑ j ∈ Finset.range D, f j) + ∑ j ∈ Finset.range D, j * f j := by
  have hsub : ∑ p ∈ (Finset.range P).filter (fun p ↦ c ≤ p), p * f (p - c) =
      ∑ p ∈ (Finset.range (c + D)).filter (fun p ↦ c ≤ p), p * f (p - c) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.range_mono hP))
      fun p hp hp' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hp hp'
    rw [hf (p - c) (by omega), mul_zero]
  rw [hsub]
  have hbij : ∑ p ∈ (Finset.range (c + D)).filter (fun p ↦ c ≤ p), p * f (p - c) =
      ∑ j ∈ Finset.range D, (c + j) * f j := by
    refine Finset.sum_nbij' (fun p ↦ p - c) (fun j ↦ j + c) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    · intro p hp; simp only [Finset.mem_filter] at hp; omega
    · intro j _; exact Nat.add_sub_cancel j c
    · intro p hp
      simp only [Finset.mem_filter] at hp
      have hpc : c + (p - c) = p := by omega
      rw [hpc]
  rw [hbij]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem sum_range_eq_of_zero_above {A B : ℕ} {f : ℕ → ℕ}
    (hA : ∀ k : ℕ, A ≤ k → f k = 0) (hB : ∀ k : ℕ, B ≤ k → f k = 0) :
    ∑ k ∈ Finset.range A, f k = ∑ k ∈ Finset.range B, f k := by
  have h1 : ∑ k ∈ Finset.range A, f k = ∑ k ∈ Finset.range (max A B), f k :=
    Finset.sum_subset (Finset.range_mono (le_max_left A B)) fun k _ hk ↦
      hA k (by simpa [Finset.mem_range] using hk)
  have h2 : ∑ k ∈ Finset.range B, f k = ∑ k ∈ Finset.range (max A B), f k :=
    Finset.sum_subset (Finset.range_mono (le_max_right A B)) fun k _ hk ↦
      hB k (by simpa [Finset.mem_range] using hk)
  exact h1.trans h2.symm

private theorem nontrivial_dual_of_nontrivial {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] [Nontrivial M] : Nontrivial (Module.Dual K M) := by
  let b := Module.Basis.ofVectorSpace K M
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have hrepr : b.repr v ≠ 0 := fun h ↦ hv (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
  refine ⟨⟨b.coord i, 0, fun h ↦ hi ?_⟩⟩
  simpa [Module.Basis.coord_apply] using LinearMap.congr_fun h v

variable {K G M₁ M₂ : Type*} [Field K] [CharZero K] [Group G] [Fintype G] [IsSimpleGroup G]
variable [AddCommGroup M₁] [Module K M₁] [Nontrivial M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Nontrivial M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]

private theorem exists_reflection_moment_step
    (hnonab : ¬ IsMulCommutative G)
    [Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))]
    (hmin : ∀ m : ℕ, (∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥) →
      ydCoinvBideg K G M₁ M₂ m 1 ≠ ⊥ →
      Module.finrank K (YDNicholsAlgebra K G (M₁ × M₂)) ≤
        Module.finrank K
          (YDNicholsAlgebra K G (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m))) :
    ∃ (m : ℕ), 2 ≤ m ∧ ydCoinvBideg K G M₁ M₂ m 1 ≠ ⊥ ∧
      (∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥) ∧
      Module.Finite K
        (YDNicholsAlgebra K G (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)) ∧
      Module.finrank K
          (YDNicholsAlgebra K G (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)) =
        Module.finrank K (YDNicholsAlgebra K G (M₁ × M₂)) ∧
      let D := Module.finrank K (YDNicholsAlgebra K G (M₁ × M₂))
      (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
        q * Module.finrank K
          (ydBidegSpace K G (Module.Dual K M₁) (YDReflectedFactor K G M₁ M₂ m) p q)) =
      (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
        q * Module.finrank K (ydBidegSpace K G M₁ M₂ p q)) ∧
      2 * (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
        q * Module.finrank K (ydBidegSpace K G M₁ M₂ p q)) + 2 ≤
      (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
        p * Module.finrank K
          (ydBidegSpace K G (Module.Dual K M₁) (YDReflectedFactor K G M₁ M₂ m) p q)) +
      (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
        p * Module.finrank K (ydBidegSpace K G M₁ M₂ p q)) := by
  let _ : Module.Finite K (YDNicholsAlgebra K G M₁) := finite_ydNicholsAlgebra_left (M₂ := M₂)
  obtain ⟨g₁, g₂, h, x₁, x₂, y, hx₁, hx₂, _, had2⟩ :=
    exists_ydAdTwo_ne_zero (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) hnonab inferInstance
  have h21_ne : ydCoinvBideg K G M₁ M₂ 2 1 ≠ ⊥ := by
    intro hbot
    have hmem : ydAdTwo K G g₁ g₂ x₁ x₂ y ∈ ydCoinvBideg K G M₁ M₂ 2 1 := by
      rw [← ydAdAct_ι_mul_ι_ydι_inr hx₁ hx₂ y]
      exact ⟨ydAdAct_mem_ydCoinv _ _,
        ydAdAct_mem_ydBidegSpace (mul_mem_ydDegSpace (ydι_mem_ydDegSpace x₁)
          (ydι_mem_ydDegSpace x₂)) (ydι_inr_mem_ydBidegSpace y)⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact had2 hmem
  obtain ⟨m, hm2, hm_ne, hmax⟩ := exists_max_ydCoinvBideg (K := K) (G := G) inferInstance h21_ne
  let _ : Module.Finite K
      (YDNicholsAlgebra K G (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)) :=
    finite_ydNicholsAlgebra_reflection hmax
  set D := Module.finrank K (YDNicholsAlgebra K G (M₁ × M₂))
  have hD_eq : Module.finrank K
      (YDNicholsAlgebra K G (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)) = D :=
    le_antisymm (finrank_ydNicholsAlgebra_reflection_le hmax) (hmin m hmax hm_ne)
  let d₁ : ℕ → ℕ := fun j ↦ Module.finrank K (ydDegSpace K G M₁ j)
  let r : ℕ → ℕ → ℕ := fun k q ↦ Module.finrank K (ydCoinvBideg K G M₁ M₂ k q)
  let b : ℕ → ℕ → ℕ := fun p q ↦ Module.finrank K (ydBidegSpace K G M₁ M₂ p q)
  let b' : ℕ → ℕ → ℕ := fun p q ↦
    Module.finrank K (ydBidegSpace K G (Module.Dual K M₁) (YDReflectedFactor K G M₁ M₂ m) p q)
  let s : ℕ → ℕ → ℕ := fun p q ↦
    Module.finrank K (YDSmashProd.ydSmashBidegSpace K G M₁ M₂ m p q)
  have hd₁0 : ∀ j : ℕ, D ≤ j → d₁ j = 0 := fun j hj ↦ by
    have hle : Module.finrank K (YDNicholsAlgebra K G M₁) ≤ D :=
      LinearMap.finrank_le_finrank_of_injective (f := (ydInlAlg K G M₁ M₂).toLinearMap)
        ydInlAlg_injective
    exact finrank_submodule_eq_zero_of_eq_bot
      (ydDegSpace_eq_bot_of_finrank_le (K := K) (G := G) (V := M₁) (hle.trans hj))
  have hb0 : ∀ p q : ℕ, D ≤ p ∨ D ≤ q → b p q = 0 := fun p q hpq ↦
    finrank_submodule_eq_zero_of_eq_bot
      (ydBidegSpace_eq_bot_of_finrank_le (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)
        (p := p) (q := q) (by omega : D ≤ p + q))
  have hb'0 : ∀ p q : ℕ, D ≤ p ∨ D ≤ q → b' p q = 0 := fun p q hpq ↦
    finrank_submodule_eq_zero_of_eq_bot
      (ydBidegSpace_eq_bot_of_finrank_le (K := K) (G := G)
        (M₁ := Module.Dual K M₁) (M₂ := YDReflectedFactor K G M₁ M₂ m)
        (p := p) (q := q) (by rw [hD_eq]; omega))
  have hr0_D : ∀ k q : ℕ, D ≤ k → r k q = 0 := fun k q hk ↦ by
    have hle : ydCoinvBideg K G M₁ M₂ k q ≤ ydBidegSpace K G M₁ M₂ k q := inf_le_right
    have hbot : ydCoinvBideg K G M₁ M₂ k q = ⊥ := eq_bot_iff.mpr (hle.trans (by
      rw [ydBidegSpace_eq_bot_of_finrank_le (p := k) (q := q) (by omega : D ≤ k + q)]))
    exact finrank_submodule_eq_zero_of_eq_bot hbot
  have hr0_gt : ∀ k q : ℕ, m * q < k → r k q = 0 := fun k q hgt ↦
    finrank_submodule_eq_zero_of_eq_bot (ydCoinvBideg_eq_bot_of_gt hmax hgt)
  set B₁ : ℕ := ∑ j ∈ Finset.range D, d₁ j
  set U₁ : ℕ := ∑ j ∈ Finset.range D, j * d₁ j
  set P₀ : ℕ := D + m * D + 1
  have hb_sum : ∀ q : ℕ, ∑ p ∈ Finset.range D, b p q =
      B₁ * ∑ k ∈ Finset.range D, r k q := fun q ↦ by
    have h1 : ∑ p ∈ Finset.range D, b p q = ∑ p ∈ Finset.range (2 * D), b p q :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun p _ hp ↦
        hb0 p q (Or.inl (by simpa [Finset.mem_range] using hp))
    rw [h1]
    have hrow : ∀ p : ℕ, b p q =
        ∑ k ∈ (Finset.range D).filter (fun k ↦ k ≤ p), r k q * d₁ (p - k) := fun p ↦ by
      rw [show b p q = ∑ k ∈ Finset.range (p + 1), r k q * d₁ (p - k) from
        finrank_ydBidegSpace_eq_sum p q]
      have hflt : (Finset.range D).filter (fun k ↦ k ≤ p) = Finset.range (min D (p + 1)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]; omega
      rw [hflt]
      symm
      refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun k hk hkn ↦ ?_
      simp only [Finset.mem_range, lt_min_iff, not_and_or, not_lt] at hk hkn
      rw [hr0_D k q (by omega), zero_mul]
    simp_rw [hrow, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hinner : ∀ k ∈ Finset.range D,
        r k q * ∑ p ∈ (Finset.range (2 * D)).filter (fun p ↦ k ≤ p), d₁ (p - k) = r k q * B₁ :=
      fun k hk ↦ by
        rw [sum_shift_eq (D := D) (P := 2 * D) (c := k)
          (by simp only [Finset.mem_range] at hk; omega) hd₁0]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, mul_comm]
  have hs_sum : ∀ q ∈ Finset.range D, ∑ p ∈ Finset.range P₀, s p q =
      B₁ * ∑ k ∈ Finset.range D, r k q := fun q hq ↦ by
    have hqD : q < D := Finset.mem_range.mp hq
    have hrow : ∀ p : ℕ, s p q =
        ∑ k ∈ (Finset.range (m * q + 1)).filter (fun k ↦ m * q - k ≤ p),
          d₁ (p - (m * q - k)) * r k q := fun p ↦
      YDSmashProd.finrank_ydSmashBidegSpace_eq_sum m p q
    simp_rw [hrow, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hinner : ∀ k ∈ Finset.range (m * q + 1),
        (∑ p ∈ (Finset.range P₀).filter (fun p ↦ m * q - k ≤ p), d₁ (p - (m * q - k))) * r k q =
          B₁ * r k q := fun k _ ↦ by
      have hP : (m * q - k) + D ≤ P₀ := by
        have hmq : m * q ≤ m * D := Nat.mul_le_mul_left m (Nat.le_of_lt hqD)
        omega
      rw [sum_shift_eq hP hd₁0]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    exact sum_range_eq_of_zero_above (fun k hk ↦ hr0_gt k q (by omega)) (fun k hk ↦ hr0_D k q hk)
  have hD_b : ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D, b p q = D := by
    symm
    exact finrank_eq_sum_finrank_ydBidegSpace (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)
      (fun p q hpq ↦ ydBidegSpace_eq_bot_of_finrank_le (by omega))
  have hD_b' : ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range P₀, b' p q = D := by
    have heq : ∀ q : ℕ, ∑ p ∈ Finset.range P₀, b' p q = ∑ p ∈ Finset.range D, b' p q := fun q ↦ by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega : D ≤ P₀)) fun p _ hp ↦
        hb'0 p q (Or.inl (by simpa [Finset.mem_range] using hp))
    simp_rw [heq]
    rw [← hD_eq]
    symm
    exact finrank_eq_sum_finrank_ydBidegSpace (K := K) (G := G)
      (M₁ := Module.Dual K M₁) (M₂ := YDReflectedFactor K G M₁ M₂ m)
      (fun p q hpq ↦ ydBidegSpace_eq_bot_of_finrank_le (by rw [hD_eq]; omega))
  have hD_s : ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range P₀, s p q = D := by
    calc
      ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range P₀, s p q
        = ∑ q ∈ Finset.range D, B₁ * ∑ k ∈ Finset.range D, r k q :=
          Finset.sum_congr rfl fun q hq ↦ hs_sum q hq
      _ = ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D, b p q :=
          Finset.sum_congr rfl fun q _ ↦ (hb_sum q).symm
      _ = D := hD_b
  have hb'_eq_s : ∀ q ∈ Finset.range D, ∀ p ∈ Finset.range P₀, b' p q = s p q := by
    have hrow_eq : ∀ q ∈ Finset.range D,
        ∑ p ∈ Finset.range P₀, b' p q = ∑ p ∈ Finset.range P₀, s p q :=
      (Finset.sum_eq_sum_iff_of_le fun q _ ↦
        Finset.sum_le_sum fun p _ ↦ finrank_ydBidegSpace_reflection_le hmax p q).mp
        (hD_b'.trans hD_s.symm)
    intro q hq p hp
    exact (Finset.sum_eq_sum_iff_of_le fun p' _ ↦
      finrank_ydBidegSpace_reflection_le hmax p' q).mp (hrow_eq q hq) p hp
  have hv_eq : (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D, q * b' p q) =
      ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D, q * b p q := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    have h1 : ∑ p ∈ Finset.range D, b' p q = ∑ p ∈ Finset.range P₀, b' p q :=
      Finset.sum_subset (Finset.range_mono (by omega : D ≤ P₀)) fun p _ hp ↦
        hb'0 p q (Or.inl (by simpa [Finset.mem_range] using hp))
    rw [h1, Finset.sum_congr rfl (fun p hp ↦ hb'_eq_s q hq p hp), hs_sum q hq, hb_sum q]
  have hu_row : ∀ q : ℕ, ∑ p ∈ Finset.range D, p * b p q =
      ∑ k ∈ Finset.range (m * q + 1), r k q * (k * B₁ + U₁) := fun q ↦ by
    have h1 : ∑ p ∈ Finset.range D, p * b p q = ∑ p ∈ Finset.range (2 * D), p * b p q :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun p _ hp ↦ by
        rw [hb0 p q (Or.inl (by simpa [Finset.mem_range] using hp)), mul_zero]
    rw [h1]
    have hrow : ∀ p : ℕ, p * b p q =
        ∑ k ∈ (Finset.range D).filter (fun k ↦ k ≤ p), r k q * (p * d₁ (p - k)) := fun p ↦ by
      rw [show b p q = ∑ k ∈ Finset.range (p + 1), r k q * d₁ (p - k) from
        finrank_ydBidegSpace_eq_sum p q, Finset.mul_sum]
      have hflt : (Finset.range D).filter (fun k ↦ k ≤ p) = Finset.range (min D (p + 1)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]; omega
      rw [hflt]
      have hsub : ∑ k ∈ Finset.range (p + 1), p * (r k q * d₁ (p - k)) =
          ∑ k ∈ Finset.range (min D (p + 1)), p * (r k q * d₁ (p - k)) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun k hk hkn ↦ ?_
        simp only [Finset.mem_range, lt_min_iff, not_and_or, not_lt] at hk hkn
        rw [hr0_D k q (by omega), zero_mul, mul_zero]
      rw [hsub]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hrow, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hinner : ∀ k ∈ Finset.range D,
        r k q * ∑ p ∈ (Finset.range (2 * D)).filter (fun p ↦ k ≤ p), p * d₁ (p - k) =
          r k q * (k * B₁ + U₁) := fun k hk ↦ by
      rw [sum_mul_shift_eq (D := D) (P := 2 * D) (c := k)
        (by simp only [Finset.mem_range] at hk; omega) hd₁0]
    rw [Finset.sum_congr rfl hinner]
    exact sum_range_eq_of_zero_above (fun k hk ↦ by rw [hr0_D k q hk, zero_mul])
      (fun k hk ↦ by rw [hr0_gt k q (by omega), zero_mul])
  have hu'_row : ∀ q ∈ Finset.range D, ∑ p ∈ Finset.range D, p * b' p q =
      ∑ k ∈ Finset.range (m * q + 1), r k q * ((m * q - k) * B₁ + U₁) := fun q hq ↦ by
    have hqD : q < D := Finset.mem_range.mp hq
    have h1 : ∑ p ∈ Finset.range D, p * b' p q = ∑ p ∈ Finset.range P₀, p * s p q := by
      have hsub : ∑ p ∈ Finset.range D, p * b' p q = ∑ p ∈ Finset.range P₀, p * b' p q :=
        Finset.sum_subset (Finset.range_mono (by omega : D ≤ P₀)) fun p _ hp ↦ by
          rw [hb'0 p q (Or.inl (by simpa [Finset.mem_range] using hp)), mul_zero]
      rw [hsub]
      exact Finset.sum_congr rfl fun p hp ↦ by rw [hb'_eq_s q hq p hp]
    rw [h1]
    have hrow : ∀ p : ℕ, p * s p q =
        ∑ k ∈ (Finset.range (m * q + 1)).filter (fun k ↦ m * q - k ≤ p),
          r k q * (p * d₁ (p - (m * q - k))) := fun p ↦ by
      rw [show s p q = ∑ k ∈ (Finset.range (m * q + 1)).filter (fun k ↦ m * q - k ≤ p),
          d₁ (p - (m * q - k)) * r k q from
        YDSmashProd.finrank_ydSmashBidegSpace_eq_sum m p q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hrow, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hP : (m * q - k) + D ≤ P₀ := by
      have hmq : m * q ≤ m * D := Nat.mul_le_mul_left m (Nat.le_of_lt hqD)
      omega
    rw [sum_mul_shift_eq hP hd₁0]
  have hu_sum : (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D, p * b' p q) +
      (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D, p * b p q) =
      m * (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D, q * b p q) +
        2 * U₁ * (∑ q ∈ Finset.range D, ∑ k ∈ Finset.range D, r k q) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ q ∈ Finset.range D,
        (∑ p ∈ Finset.range D, p * b' p q) + (∑ p ∈ Finset.range D, p * b p q) =
          m * (∑ p ∈ Finset.range D, q * b p q) + 2 * U₁ * (∑ k ∈ Finset.range D, r k q) :=
      fun q hq ↦ by
        rw [hu'_row q hq, hu_row q, ← Finset.sum_add_distrib]
        have hk_add : ∀ k ∈ Finset.range (m * q + 1),
            r k q * ((m * q - k) * B₁ + U₁) + r k q * (k * B₁ + U₁) =
              m * q * B₁ * r k q + 2 * U₁ * r k q := fun k hk ↦ by
          have hle : k ≤ m * q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hadd : (m * q - k) + k = m * q := Nat.sub_add_cancel hle
          calc
            r k q * ((m * q - k) * B₁ + U₁) + r k q * (k * B₁ + U₁)
              = r k q * (((m * q - k) + k) * B₁) + 2 * U₁ * r k q := by ring
            _ = m * q * B₁ * r k q + 2 * U₁ * r k q := by rw [hadd]; ring
        rw [Finset.sum_congr rfl hk_add, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum,
          sum_range_eq_of_zero_above (A := m * q + 1) (B := D)
            (fun k hk ↦ hr0_gt k q (by omega)) (fun k hk ↦ hr0_D k q hk),
          ← Finset.mul_sum, hb_sum q]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hD_ge_two : 2 ≤ D := by
    by_contra hlt
    have h1D : D ≤ 1 := by omega
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : M₁)
    have hmem : ydι K G (M₁ × M₂) (x₀, 0) ∈ ydDegSpace K G (M₁ × M₂) 1 := ydι_mem_ydDegSpace _
    rw [ydDegSpace_eq_bot_of_finrank_le h1D, Submodule.mem_bot] at hmem
    exact hx₀ (congrArg Prod.fst (ydι_injective (hmem.trans (map_zero _).symm)))
  have hU₁_pos : 1 ≤ U₁ := by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : M₁)
    let _ : AddCommGroup (ydDegSpace K G M₁ 1) := Module.addCommMonoidToAddCommGroup K
    let _ : Module.Finite K (ydDegSpace K G M₁ 1) :=
      Module.Finite.of_surjective
        (LinearMap.codRestrict (ydDegSpace K G M₁ 1) (ydDegProj K G M₁ 1)
          (ydDegProj_mem_ydDegSpace 1))
        (fun x ↦ ⟨x.1, Subtype.ext (ydDegProj_of_mem x.2)⟩)
    let _ : Nontrivial (ydDegSpace K G M₁ 1) :=
      ⟨⟨⟨ydι K G M₁ x₀, ydι_mem_ydDegSpace x₀⟩, 0, fun h ↦
        hx₀ (ydι_injective ((congrArg Subtype.val h).trans (map_zero _).symm))⟩⟩
    have hd1 : 1 ≤ d₁ 1 := Module.finrank_pos (R := K) (M := ydDegSpace K G M₁ 1)
    have h1mem : (1 : ℕ) ∈ Finset.range D := Finset.mem_range.mpr (by omega)
    calc
      1 ≤ 1 * d₁ 1 := by omega
      _ ≤ ∑ j ∈ Finset.range D, j * d₁ j :=
          Finset.single_le_sum (f := fun j ↦ j * d₁ j) (fun _ _ ↦ Nat.zero_le _) h1mem
  have hR_pos : 1 ≤ ∑ q ∈ Finset.range D, ∑ k ∈ Finset.range D, r k q := by
    let _ : AddCommGroup (ydCoinvBideg K G M₁ M₂ 0 0) := Module.addCommMonoidToAddCommGroup K
    let _ : Module.Finite K (ydCoinvBideg K G M₁ M₂ 0 0) :=
      Module.Finite.of_surjective
        (LinearMap.codRestrict (ydCoinvBideg K G M₁ M₂ 0 0)
          (ydBidegProj K G M₁ M₂ 0 0 ∘ₗ ydRadfordProj K G M₁ M₂)
          (fun x ↦ ⟨ydBidegProj_mem_ydCoinv 0 0 (ydRadfordProj_mem_ydCoinv x),
            ydBidegProj_mem 0 0 _⟩))
        (fun x ↦ ⟨x.1, Subtype.ext (by
          change ydBidegProj K G M₁ M₂ 0 0 (ydRadfordProj K G M₁ M₂ x.1) = x.1
          rw [ydRadfordProj_of_mem_ydCoinv x.2.1, ydBidegProj_of_mem x.2.2])⟩)
    let _ : Nontrivial (ydCoinvBideg K G M₁ M₂ 0 0) :=
      ⟨⟨⟨1, (ydCoinv K G M₁ M₂).one_mem, one_mem_ydBidegSpace⟩, 0,
        fun h ↦ ydNichols_one_ne_zero (congrArg Subtype.val h)⟩⟩
    have hr00 : 1 ≤ r 0 0 := Module.finrank_pos (R := K) (M := ydCoinvBideg K G M₁ M₂ 0 0)
    have h0mem : (0 : ℕ) ∈ Finset.range D := Finset.mem_range.mpr (by omega)
    calc
      1 ≤ r 0 0 := hr00
      _ ≤ ∑ k ∈ Finset.range D, r k 0 :=
          Finset.single_le_sum (f := fun k ↦ r k 0) (fun _ _ ↦ Nat.zero_le _) h0mem
      _ ≤ ∑ q ∈ Finset.range D, ∑ k ∈ Finset.range D, r k q :=
          Finset.single_le_sum (f := fun q ↦ ∑ k ∈ Finset.range D, r k q)
            (fun _ _ ↦ Nat.zero_le _) h0mem
  have hineq : 2 * (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D, q * b p q) + 2 ≤
      (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D, p * b' p q) +
        (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D, p * b p q) := by
    rw [hu_sum]
    have hmv : 2 * (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D, q * b p q) ≤
        m * (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D, q * b p q) :=
      Nat.mul_le_mul_right _ hm2
    have h2 : 2 ≤ 2 * U₁ * (∑ q ∈ Finset.range D, ∑ k ∈ Finset.range D, r k q) := by
      calc
        2 = 2 * 1 * 1 := by ring
        _ ≤ 2 * U₁ * (∑ q ∈ Finset.range D, ∑ k ∈ Finset.range D, r k q) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hU₁_pos) hR_pos
    omega
  exact ⟨m, hm2, hm_ne, hmax, inferInstance, hD_eq, hv_eq, hineq⟩

end FirstMomentReflection

/-! ### 4. Minimal-Dimension Descent and Simplicity Theorem -/

section MinimalDescent

universe u v w

private structure YDPair (K : Type u) (G : Type v) [Field K] [Group G] where
  M₁ : Type u
  M₂ : Type u
  instAdd₁ : AddCommGroup M₁
  instMod₁ : Module K M₁
  instNontriv₁ : Nontrivial M₁
  instAct₁ : Module (MonoidAlgebra K G) M₁
  instTower₁ : IsScalarTower K (MonoidAlgebra K G) M₁
  instComod₁ : TauCeti.Comodule K (MonoidAlgebra K G) M₁
  instYD₁ : YetterDrinfeldModule K G M₁
  instAdd₂ : AddCommGroup M₂
  instMod₂ : Module K M₂
  instNontriv₂ : Nontrivial M₂
  instAct₂ : Module (MonoidAlgebra K G) M₂
  instTower₂ : IsScalarTower K (MonoidAlgebra K G) M₂
  instComod₂ : TauCeti.Comodule K (MonoidAlgebra K G) M₂
  instYD₂ : YetterDrinfeldModule K G M₂
  instFin : Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))

private noncomputable def YDPair.dim {K : Type u} {G : Type v} [Field K] [Group G]
    (P : YDPair K G) : ℕ :=
  let _ := P.instAdd₁; let _ := P.instMod₁; let _ := P.instAct₁
  let _ := P.instTower₁; let _ := P.instComod₁; let _ := P.instYD₁
  let _ := P.instAdd₂; let _ := P.instMod₂; let _ := P.instAct₂
  let _ := P.instTower₂; let _ := P.instComod₂; let _ := P.instYD₂
  Module.finrank K (YDNicholsAlgebra K G (P.M₁ × P.M₂))

private noncomputable def YDPair.uMom {K : Type u} {G : Type v} [Field K] [Group G]
    (P : YDPair K G) (D : ℕ) : ℕ :=
  let _ := P.instAdd₁; let _ := P.instMod₁; let _ := P.instAct₁
  let _ := P.instTower₁; let _ := P.instComod₁; let _ := P.instYD₁
  let _ := P.instAdd₂; let _ := P.instMod₂; let _ := P.instAct₂
  let _ := P.instTower₂; let _ := P.instComod₂; let _ := P.instYD₂
  ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D, p * Module.finrank K (ydBidegSpace K G P.M₁ P.M₂ p q)

private noncomputable def YDPair.vMom {K : Type u} {G : Type v} [Field K] [Group G]
    (P : YDPair K G) (D : ℕ) : ℕ :=
  let _ := P.instAdd₁; let _ := P.instMod₁; let _ := P.instAct₁
  let _ := P.instTower₁; let _ := P.instComod₁; let _ := P.instYD₁
  let _ := P.instAdd₂; let _ := P.instMod₂; let _ := P.instAct₂
  let _ := P.instTower₂; let _ := P.instComod₂; let _ := P.instYD₂
  ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D, q * Module.finrank K (ydBidegSpace K G P.M₁ P.M₂ p q)

private theorem YDPair.vMom_le_sq {K : Type u} {G : Type v} [Field K] [Group G]
    (P : YDPair K G) {D : ℕ} (hD : P.dim = D) : P.vMom D ≤ D * D := by
  let _ := P.instAdd₁; let _ := P.instMod₁; let _ := P.instAct₁
  let _ := P.instTower₁; let _ := P.instComod₁; let _ := P.instYD₁
  let _ := P.instAdd₂; let _ := P.instMod₂; let _ := P.instAct₂
  let _ := P.instTower₂; let _ := P.instComod₂; let _ := P.instYD₂
  let _ := P.instFin
  have hsum : ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
      Module.finrank K (ydBidegSpace K G P.M₁ P.M₂ p q) = D := by
    rw [← hD]
    symm
    exact finrank_eq_sum_finrank_ydBidegSpace (K := K) (G := G) (M₁ := P.M₁) (M₂ := P.M₂)
      (fun p q hpq ↦ ydBidegSpace_eq_bot_of_finrank_le (by
        change P.dim ≤ p + q; rw [hD]; omega))
  calc
    P.vMom D ≤ ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
        D * Module.finrank K (ydBidegSpace K G P.M₁ P.M₂ p q) :=
      Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun p _ ↦
        Nat.mul_le_mul_right _ (Nat.le_of_lt (Finset.mem_range.mp hq))
    _ = D * ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
        Module.finrank K (ydBidegSpace K G P.M₁ P.M₂ p q) := by
      simp_rw [← Finset.mul_sum]
    _ = D * D := by rw [hsum]

private theorem ydPair_step {K : Type u} {G : Type v} [Field K] [CharZero K]
    [Group G] [Finite G] [IsSimpleGroup G] (hnonab : ¬ IsMulCommutative G)
    {D : ℕ} (hmin : ∀ Q : YDPair K G, D ≤ Q.dim) (P : YDPair K G) (hP : P.dim = D) :
    ∃ Q : YDPair K G, Q.dim = D ∧
      ((P.vMom D : ℤ) - P.uMom D) + 2 ≤ (Q.vMom D : ℤ) - Q.uMom D := by
  let _ := Fintype.ofFinite G
  let _ := P.instAdd₁; let _ := P.instMod₁; let _ := P.instNontriv₁; let _ := P.instAct₁
  let _ := P.instTower₁; let _ := P.instComod₁; let _ := P.instYD₁
  let _ := P.instAdd₂; let _ := P.instMod₂; let _ := P.instNontriv₂; let _ := P.instAct₂
  let _ := P.instTower₂; let _ := P.instComod₂; let _ := P.instYD₂
  let _ := P.instFin
  obtain ⟨m, _, hm_ne, _, hfin', hD', hv_eq, hineq⟩ :=
    exists_reflection_moment_step (K := K) (G := G) (M₁ := P.M₁) (M₂ := P.M₂) hnonab
      (fun m hmax hm_ne ↦ by
        let _ : Nontrivial (Module.Dual K P.M₁) := nontrivial_dual_of_nontrivial
        let _ : Nontrivial (YDReflectedFactor K G P.M₁ P.M₂ m) :=
          YDReflectedFactor.nontrivial_iff.mpr hm_ne
        let _ := finite_ydNicholsAlgebra_reflection (K := K) (G := G) (M₁ := P.M₁) (M₂ := P.M₂) hmax
        let R : YDPair K G :=
          { M₁ := Module.Dual K P.M₁
            M₂ := YDReflectedFactor K G P.M₁ P.M₂ m
            instAdd₁ := inferInstance, instMod₁ := inferInstance, instNontriv₁ := inferInstance
            instAct₁ := inferInstance, instTower₁ := inferInstance
            instComod₁ := inferInstance, instYD₁ := inferInstance
            instAdd₂ := inferInstance, instMod₂ := inferInstance, instNontriv₂ := inferInstance
            instAct₂ := inferInstance, instTower₂ := inferInstance
            instComod₂ := inferInstance, instYD₂ := inferInstance
            instFin := inferInstance }
        have hle := hmin R
        rwa [← hP] at hle)
  have hP' : Module.finrank K (YDNicholsAlgebra K G (P.M₁ × P.M₂)) = D := hP
  let _ : Nontrivial (Module.Dual K P.M₁) := nontrivial_dual_of_nontrivial
  let _ : Nontrivial (YDReflectedFactor K G P.M₁ P.M₂ m) :=
    YDReflectedFactor.nontrivial_iff.mpr hm_ne
  let _ := hfin'
  have hfin_swap : Module.Finite K
      (YDNicholsAlgebra K G (YDReflectedFactor K G P.M₁ P.M₂ m × Module.Dual K P.M₁)) :=
    Module.Finite.equiv (ydSwapNicholsEquiv K G _ _).toLinearEquiv
  let Q : YDPair K G :=
    { M₁ := YDReflectedFactor K G P.M₁ P.M₂ m
      M₂ := Module.Dual K P.M₁
      instAdd₁ := inferInstance, instMod₁ := inferInstance, instNontriv₁ := inferInstance
      instAct₁ := inferInstance, instTower₁ := inferInstance
      instComod₁ := inferInstance, instYD₁ := inferInstance
      instAdd₂ := inferInstance, instMod₂ := inferInstance, instNontriv₂ := inferInstance
      instAct₂ := inferInstance, instTower₂ := inferInstance
      instComod₂ := inferInstance, instYD₂ := inferInstance
      instFin := hfin_swap }
  have hQ_dim : Q.dim = D := by
    change Module.finrank K
      (YDNicholsAlgebra K G (YDReflectedFactor K G P.M₁ P.M₂ m × Module.Dual K P.M₁)) = D
    rw [← finrank_ydNicholsAlgebra_swap, hD']
    exact hP
  have hQu : Q.uMom D = P.vMom D := by
    change ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
        p * Module.finrank K
          (ydBidegSpace K G (YDReflectedFactor K G P.M₁ P.M₂ m) (Module.Dual K P.M₁) p q) =
      ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
        q * Module.finrank K (ydBidegSpace K G P.M₁ P.M₂ p q)
    rw [Finset.sum_comm]
    have hsw : ∀ p q : ℕ, Module.finrank K
        (ydBidegSpace K G (YDReflectedFactor K G P.M₁ P.M₂ m) (Module.Dual K P.M₁) p q) =
      Module.finrank K
        (ydBidegSpace K G (Module.Dual K P.M₁) (YDReflectedFactor K G P.M₁ P.M₂ m) q p) :=
      fun p q ↦ finrank_ydBidegSpace_swap p q
    simp_rw [hsw]
    rw [hP'] at hv_eq
    exact hv_eq
  have hQv : Q.vMom D = ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
      p * Module.finrank K
        (ydBidegSpace K G (Module.Dual K P.M₁) (YDReflectedFactor K G P.M₁ P.M₂ m) p q) := by
    change ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
        q * Module.finrank K
          (ydBidegSpace K G (YDReflectedFactor K G P.M₁ P.M₂ m) (Module.Dual K P.M₁) p q) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [finrank_ydBidegSpace_swap]
  have hineq' : 2 * P.vMom D + 2 ≤ Q.vMom D + P.uMom D := by
    rw [hQv]
    rw [hP'] at hineq
    exact hineq
  refine ⟨Q, hQ_dim, ?_⟩
  rw [hQu]
  omega

/-- Over a characteristic-zero field `K` and a finite nonabelian simple group `G`, no pair of
nontrivial Yetter–Drinfeld modules `M₁, M₂ : Type u` has finite-dimensional Nichols algebra
`ℬ(M₁ × M₂)`. -/
theorem not_finite_ydNicholsAlgebra_prod {K : Type u} [Field K] [CharZero K]
    {G : Type v} [Group G] [Finite G] [IsSimpleGroup G] (hnonab : ¬ IsMulCommutative G)
    (M₁ M₂ : Type u)
    [AddCommGroup M₁] [Module K M₁] [Nontrivial M₁] [Module (MonoidAlgebra K G) M₁]
    [IsScalarTower K (MonoidAlgebra K G) M₁] [TauCeti.Comodule K (MonoidAlgebra K G) M₁]
    [YetterDrinfeldModule K G M₁]
    [AddCommGroup M₂] [Module K M₂] [Nontrivial M₂] [Module (MonoidAlgebra K G) M₂]
    [IsScalarTower K (MonoidAlgebra K G) M₂] [TauCeti.Comodule K (MonoidAlgebra K G) M₂]
    [YetterDrinfeldModule K G M₂] :
    ¬ Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂)) := by
  intro hfin
  let P₀ : YDPair K G :=
    { M₁ := M₁, M₂ := M₂
      instAdd₁ := inferInstance, instMod₁ := inferInstance, instNontriv₁ := inferInstance
      instAct₁ := inferInstance, instTower₁ := inferInstance
      instComod₁ := inferInstance, instYD₁ := inferInstance
      instAdd₂ := inferInstance, instMod₂ := inferInstance, instNontriv₂ := inferInstance
      instAct₂ := inferInstance, instTower₂ := inferInstance
      instComod₂ := inferInstance, instYD₂ := inferInstance
      instFin := hfin }
  classical
  have hex : ∃ d : ℕ, ∃ P : YDPair K G, P.dim = d := ⟨P₀.dim, P₀, rfl⟩
  set D := Nat.find hex
  obtain ⟨P₁, hP₁⟩ := Nat.find_spec hex
  have hmin : ∀ Q : YDPair K G, D ≤ Q.dim := fun Q ↦ Nat.find_min' hex ⟨Q, rfl⟩
  have hiter : ∀ n : ℕ, ∃ Q : YDPair K G, Q.dim = D ∧
      ((P₁.vMom D : ℤ) - P₁.uMom D) + 2 * (n : ℤ) ≤ (Q.vMom D : ℤ) - Q.uMom D := by
    intro n
    induction n with
    | zero => exact ⟨P₁, hP₁, by omega⟩
    | succ n ih =>
      obtain ⟨Q, hQ, hbound⟩ := ih
      obtain ⟨Q', hQ', hstep⟩ := ydPair_step hnonab hmin Q hQ
      exact ⟨Q', hQ', by omega⟩
  obtain ⟨Q, hQ, hbound⟩ := hiter (D * D + P₁.uMom D + 1)
  have hle := Q.vMom_le_sq hQ
  omega

/-- Over any characteristic-zero field `K` and finite nonabelian simple group `G`, every
finite-dimensional nontrivial Yetter–Drinfeld module `V : Type w` whose Nichols algebra `ℬ(V)` is
finite-dimensional is simple. -/
theorem isSimpleYDModule_of_finite_nichols_of_isSimpleGroup
    {K : Type u} [Field K] [CharZero K]
    {G : Type v} [Group G] [Finite G] [IsSimpleGroup G] (hnonab : ¬ IsMulCommutative G)
    (V : Type w) [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]
    (hfin : Module.Finite K (YDNicholsAlgebra K G V)) :
    IsSimpleYDModule K G V := by
  rw [isSimpleYDModule_iff]
  refine ⟨inferInstance, fun S hS ↦ ?_⟩
  by_contra hneither
  push Not at hneither
  obtain ⟨hS_bot, hS_top⟩ := hneither
  obtain ⟨T, hT, hST⟩ := exists_isCompl_ydSubmodule hS
  have hT_bot : T ≠ ⊥ := fun h ↦ hS_top (by
    have := hST.sup_eq_top
    rwa [h, sup_bot_eq] at this)
  let _ := hS.toModule; let _ := hS.toIsScalarTower
  let _ := hS.toComodule; let _ := hS.toYetterDrinfeldModule
  let _ := hT.toModule; let _ := hT.toIsScalarTower
  let _ := hT.toComodule; let _ := hT.toYetterDrinfeldModule
  let _ : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS_bot
  let _ : Nontrivial T := Submodule.nontrivial_iff_ne_bot.mpr hT_bot
  let eS : S ≃ₗ[K] (Fin (Module.finrank K S) → K) := (Module.finBasis K S).equivFun
  let eT : T ≃ₗ[K] (Fin (Module.finrank K T) → K) := (Module.finBasis K T).equivFun
  let _ : Nontrivial (Fin (Module.finrank K S) → K) := eS.symm.toEquiv.nontrivial
  let _ : Nontrivial (Fin (Module.finrank K T) → K) := eT.symm.toEquiv.nontrivial
  let _ := ydTransportModule K G eS
  let _ := ydTransportIsScalarTower K G eS
  let _ := ydTransportComodule K G eS
  let _ := ydTransportYetterDrinfeld K G eS
  let _ := ydTransportModule K G eT
  let _ := ydTransportIsScalarTower K G eT
  let _ := ydTransportComodule K G eT
  let _ := ydTransportYetterDrinfeld K G eT
  let eProd : (S × T) ≃ₗ[K] ((Fin (Module.finrank K S) → K) × (Fin (Module.finrank K T) → K)) :=
    eS.prodCongr eT
  have heProd_braid :
      let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (S × T)
      let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
        ((Fin (Module.finrank K S) → K) × (Fin (Module.finrank K T) → K))
      IsBraidedLinearMap K eProd.toLinearMap := by
    refine isBraidedLinearMap_of_ydHom eProd.toLinearMap (fun g x ↦ ?_) (fun g x hx ↦ ?_)
    · apply Prod.ext
      · change eS (MonoidAlgebra.single g (1 : K) • x.1) =
          eS (MonoidAlgebra.single g (1 : K) • eS.symm (eS x.1))
        simp
      · change eT (MonoidAlgebra.single g (1 : K) • x.2) =
          eT (MonoidAlgebra.single g (1 : K) • eT.symm (eT x.2))
        simp
    · rw [mem_weightSpace_prod_iff] at hx ⊢
      exact ⟨(mem_weightSpace_ydTransport_iff eS).mpr (by simpa [eProd] using hx.1),
        (mem_weightSpace_ydTransport_iff eT).mpr (by simpa [eProd] using hx.2)⟩
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G (S × T)
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
    ((Fin (Module.finrank K S) → K) × (Fin (Module.finrank K T) → K))
  let eAlg := (ydProdNicholsEquivOfIsCompl hS hT hST).symm.trans
    (BraidedNicholsAlgebra.mapEquiv eProd heProd_braid)
  let _ := hfin
  have hfin_prod : Module.Finite K
      (YDNicholsAlgebra K G ((Fin (Module.finrank K S) → K) × (Fin (Module.finrank K T) → K))) :=
    Module.Finite.equiv eAlg.toLinearEquiv
  exact not_finite_ydNicholsAlgebra_prod hnonab
    (Fin (Module.finrank K S) → K) (Fin (Module.finrank K T) → K) hfin_prod

end MinimalDescent

end NicholsAlgebra
