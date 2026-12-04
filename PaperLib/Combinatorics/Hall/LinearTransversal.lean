module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Lattice

/-!
# Rado's Linear Transversal Theorem and Dual Intersection Enlargement

Given a finite family `𝒜 : ι → Submodule K E` of subspaces of a vector space `E` over a division
ring `K`, Rado's independent transversal theorem (R. Rado, *A theorem on independence relations*,
Quart. J. Math. Oxford Ser. 13 (1942), 83–89) characterizes when one can select a linearly
independent family of representatives `x : ι → E` with `x i ∈ 𝒜 i` for every `i : ι`: such a
linear transversal exists if and only if every finite index subset `J : Finset ι` satisfies the
dimension bound `(#J : Cardinal) ≤ Module.rank K ↥(⨆ i ∈ J, 𝒜 i)`.

The proof proceeds by induction on `Fintype.card ι` via Halmos–Vaughan critical index sets,
requiring neither commutativity nor infinitude of `K` and imposing no finite-dimensionality
assumption on the ambient space `E`. Specializing to finite-dimensional subspaces (or a
finite-dimensional ambient space) replaces `Module.rank` by `Module.finrank`.

Over a field `K` with `[FiniteDimensional K E]`, applying Rado's criterion to the dual annihilator
family `i ↦ (𝒜 i).dualAnnihilator` in `Module.Dual K E` yields the dual intersection enlargement
theorem: the codimension bound `Module.finrank K ↥(⨅ i ∈ J, 𝒜 i) + #J ≤ Module.finrank K E` holds
for all `J : Finset ι` if and only if each `𝒜 i` can be enlarged to a subspace `ℬ i ≥ 𝒜 i` such
that `Module.finrank K ↥(⨅ i ∈ J, ℬ i) + #J = Module.finrank K E` holds with equality for all
`J : Finset ι`. All declarations in this module hold under standard Lean axioms.

## Main declarations

- `Submodule.exists_linearIndependent_mem_iff_le_rank`: Rado's linear transversal criterion in
  terms of `Module.rank` over an arbitrary division ring and ambient module.
- `Submodule.exists_linearIndependent_mem_iff_le_finrank_of_finiteDimensional`,
  `Submodule.exists_linearIndependent_mem_iff_le_finrank`: `Module.finrank` specializations for
  families of finite-dimensional subspaces and finite-dimensional ambient spaces.
- `Submodule.dualAnnihilator_biInf`: finite indexed intersection formula
  `(⨅ i ∈ J, 𝒜 i).dualAnnihilator = ⨆ i ∈ J, (𝒜 i).dualAnnihilator`.
- `Submodule.exists_le_finrank_biInf_eq`, `Submodule.exists_le_finrank_biInf_eq_sub_iff`,
  `Submodule.exists_le_finrank_biInf_eq_sub`: dual intersection enlargement characterizations in
  `ℕ`-addition and `ℤ`-subtraction forms.
- `Submodule.exists_linearIndependent_and_biInf_enlargement_fin3_rat`,
  `Submodule.not_exists_linearIndependent_duplicate_line_fin3_rat`: concrete positive and
  negative sharpness witnesses on `Fin 3 → ℚ`.
-/

public section

open scoped Finset

namespace Submodule

section RadoRank

private lemma biSup_map_embedding {α β γ : Type*} [CompleteLattice γ] (e : α ↪ β)
    (J : Finset α) (f : β → γ) :
    (⨆ b ∈ J.map e, f b) = ⨆ a ∈ J, f (e a) := by
  refine le_antisymm (iSup₂_le fun b hb ↦ ?_) (iSup₂_le fun a ha ↦ ?_)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    exact le_iSup₂_of_le a ha le_rfl
  · exact le_iSup₂_of_le (e a) (Finset.mem_map_of_mem e ha) le_rfl

private lemma nat_add_one_le_cardinal_of_lt {m : ℕ} {κ : Cardinal} (h : (m : Cardinal) < κ) :
    ((m + 1 : ℕ) : Cardinal) ≤ κ := by
  rcases lt_or_ge κ Cardinal.aleph0 with hfin | hinf
  · obtain ⟨k, rfl⟩ := Cardinal.lt_aleph0.mp hfin
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp h))
  · exact (Cardinal.natCast_lt_aleph0.le).trans hinf

private lemma nat_le_cardinal_of_add_one_le_add {m : ℕ} {a b : Cardinal}
    (h : ((m + 1 : ℕ) : Cardinal) ≤ a + b) (hb : b ≤ 1) :
    (m : Cardinal) ≤ a := by
  rcases lt_or_ge a Cardinal.aleph0 with ha_fin | ha_inf
  · obtain ⟨k, rfl⟩ := Cardinal.lt_aleph0.mp ha_fin
    have hb_fin : b < Cardinal.aleph0 := hb.trans_lt (by simp)
    obtain ⟨r, rfl⟩ := Cardinal.lt_aleph0.mp hb_fin
    have hr : r ≤ 1 := by exact_mod_cast hb
    have hmk : m + 1 ≤ k + r := by exact_mod_cast h
    exact Nat.cast_le.mpr (by omega)
  · exact (Cardinal.natCast_lt_aleph0.le).trans ha_inf

private lemma isCrit_union_aux {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    {n : ℕ} {ℬ : Fin n → Submodule K E}
    (hℬ : ∀ J : Finset (Fin n), (#J : Cardinal) ≤ Module.rank K ↥(⨆ j ∈ J, ℬ j))
    {J₁ J₂ : Finset (Fin n)}
    (h₁ : Module.rank K ↥(⨆ j ∈ J₁, ℬ j) = (#J₁ : Cardinal))
    (h₂ : Module.rank K ↥(⨆ j ∈ J₂, ℬ j) = (#J₂ : Cardinal)) :
    Module.rank K ↥(⨆ j ∈ J₁ ∪ J₂, ℬ j) = (#(J₁ ∪ J₂) : Cardinal) := by
  set W₁ : Submodule K E := ⨆ j ∈ J₁, ℬ j
  set W₂ : Submodule K E := ⨆ j ∈ J₂, ℬ j
  have hfd₁ : FiniteDimensional K ↥W₁ := Module.finite_of_rank_eq_nat h₁
  have hfd₂ : FiniteDimensional K ↥W₂ := Module.finite_of_rank_eq_nat h₂
  have hfr₁ : Module.finrank K ↥W₁ = #J₁ :=
    Nat.cast_injective ((Module.finrank_eq_rank K ↥W₁).trans h₁)
  have hfr₂ : Module.finrank K ↥W₂ = #J₂ :=
    Nat.cast_injective ((Module.finrank_eq_rank K ↥W₂).trans h₂)
  have hfd_inf : FiniteDimensional K ↥(W₁ ⊓ W₂) :=
    FiniteDimensional.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  have h_inter_le : (⨆ j ∈ J₁ ∩ J₂, ℬ j) ≤ W₁ ⊓ W₂ :=
    le_inf (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Finset.mem_of_mem_inter_left hj) le_rfl)
      (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Finset.mem_of_mem_inter_right hj) le_rfl)
  have h_inter_card : #(J₁ ∩ J₂) ≤ Module.finrank K ↥(W₁ ⊓ W₂) := by
    have hle : (#(J₁ ∩ J₂) : Cardinal) ≤ (Module.finrank K ↥(W₁ ⊓ W₂) : Cardinal) :=
      (hℬ (J₁ ∩ J₂)).trans ((Submodule.rank_mono h_inter_le).trans_eq
        (Module.finrank_eq_rank K ↥(W₁ ⊓ W₂)).symm)
    exact Nat.cast_le.mp hle
  have h_sup_eq : (⨆ j ∈ J₁ ∪ J₂, ℬ j) = W₁ ⊔ W₂ := Finset.iSup_union
  have h_mod : Module.finrank K ↥(W₁ ⊔ W₂) + Module.finrank K ↥(W₁ ⊓ W₂) = #J₁ + #J₂ := by
    rw [Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂, hfr₁, hfr₂]
  have h_idx : #(J₁ ∪ J₂) + #(J₁ ∩ J₂) = #J₁ + #J₂ := Finset.card_union_add_card_inter J₁ J₂
  have h_union_le : Module.finrank K ↥(W₁ ⊔ W₂) ≤ #(J₁ ∪ J₂) := by omega
  refine le_antisymm ?_ (hℬ (J₁ ∪ J₂))
  rw [h_sup_eq, ← Module.finrank_eq_rank K ↥(W₁ ⊔ W₂)]
  exact Nat.cast_le.mpr h_union_le

private lemma exists_max_crit_fin {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    {n : ℕ} (ℬ : Fin n → Submodule K E)
    (hℬ : ∀ J : Finset (Fin n), (#J : Cardinal) ≤ Module.rank K ↥(⨆ j ∈ J, ℬ j)) :
    ∃ J_max : Finset (Fin n),
      Module.rank K ↥(⨆ j ∈ J_max, ℬ j) = (#J_max : Cardinal) ∧
      ∀ J : Finset (Fin n),
        Module.rank K ↥(⨆ j ∈ J, ℬ j) = (#J : Cardinal) → J ⊆ J_max := by
  classical
  let IsCrit : Finset (Fin n) → Prop :=
    fun J ↦ Module.rank K ↥(⨆ j ∈ J, ℬ j) = (#J : Cardinal)
  have h_empty : IsCrit ∅ := by simp [IsCrit]
  let 𝒞 : Finset (Finset (Fin n)) := Finset.univ.filter IsCrit
  have h_biUnion : ∀ 𝒟 : Finset (Finset (Fin n)), (∀ S ∈ 𝒟, IsCrit S) →
      IsCrit (𝒟.biUnion id) := by
    intro 𝒟
    induction 𝒟 using Finset.induction_on with
    | empty =>
      intro _
      simpa using h_empty
    | insert S 𝒟 _ ih =>
      intro hmem
      rw [Finset.biUnion_insert]
      exact isCrit_union_aux hℬ (hmem S (Finset.mem_insert_self S 𝒟))
        (ih fun T hT ↦ hmem T (Finset.mem_insert_of_mem hT))
  refine ⟨𝒞.biUnion id, h_biUnion 𝒞 fun S hS ↦ (Finset.mem_filter.mp hS).2, fun J hJ ↦ ?_⟩
  exact Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩)

private lemma quotient_rado_bound_aux {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    {n : ℕ} (ℬ : Fin n → Submodule K E)
    (hℬ : ∀ J : Finset (Fin n), (#J : Cardinal) ≤ Module.rank K ↥(⨆ j ∈ J, ℬ j))
    {J_max : Finset (Fin n)}
    (hmax : ∀ J : Finset (Fin n),
      Module.rank K ↥(⨆ j ∈ J, ℬ j) = (#J : Cardinal) → J ⊆ J_max)
    {v₀ : E} (hv₀ : v₀ ∉ ⨆ j ∈ J_max, ℬ j) (J : Finset (Fin n)) :
    (#J : Cardinal) ≤
      Module.rank K ↥(⨆ j ∈ J, (ℬ j).map (Submodule.span K {v₀}).mkQ) := by
  set L : Submodule K E := Submodule.span K {v₀}
  set q : E →ₗ[K] E ⧸ L := L.mkQ
  set W : Submodule K E := ⨆ j ∈ J, ℬ j
  have hmap_eq : (⨆ j ∈ J, (ℬ j).map q) = W.map q := by
    simp only [W, Submodule.map_iSup]
  rw [hmap_eq]
  let f : ↥W →ₗ[K] E ⧸ L := q.comp W.subtype
  have hrange : LinearMap.range f = W.map q := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hrn : Module.rank K ↥(W.map q) + Module.rank K ↥(LinearMap.ker f) = Module.rank K ↥W := by
    rw [← hrange]
    exact LinearMap.rank_range_add_rank_ker f
  by_cases hvW : v₀ ∈ W
  · have hnot_crit : Module.rank K ↥W ≠ (#J : Cardinal) := by
      intro hcrit
      have hsub : J ⊆ J_max := hmax J hcrit
      have hWle : W ≤ ⨆ j ∈ J_max, ℬ j :=
        iSup₂_le fun j hj ↦ le_iSup₂_of_le j (hsub hj) le_rfl
      exact hv₀ (hWle hvW)
    have hlt : (#J : Cardinal) < Module.rank K ↥W := lt_of_le_of_ne (hℬ J) hnot_crit.symm
    have hsucc : ((#J + 1 : ℕ) : Cardinal) ≤ Module.rank K ↥W := nat_add_one_le_cardinal_of_lt hlt
    have hker_le : LinearMap.ker f ≤ Submodule.span K ({⟨v₀, hvW⟩} : Set ↥W) := by
      intro w hw
      have hqw : (w : E) ∈ L := by
        simpa [f, q, Submodule.ker_mkQ] using hw
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hqw
      refine Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext ?_⟩
      exact hc
    have hker_rank : Module.rank K ↥(LinearMap.ker f) ≤ 1 := by
      refine (Submodule.rank_mono hker_le).trans ?_
      simpa using rank_span_le (R := K) ({⟨v₀, hvW⟩} : Set ↥W)
    rw [← hrn] at hsucc
    exact nat_le_cardinal_of_add_one_le_add hsucc hker_rank
  · have hker_bot : LinearMap.ker f = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have hqw : (w : E) ∈ L := by
        simpa [f, q, Submodule.ker_mkQ] using hw
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hqw
      rcases eq_or_ne c 0 with rfl | hc0
      · apply Subtype.ext
        simpa using hc.symm
      · exfalso
        have hv_eq : v₀ = c⁻¹ • (w : E) := by
          rw [← hc, inv_smul_smul₀ hc0]
        exact hvW (hv_eq ▸ W.smul_mem c⁻¹ w.2)
    rw [hker_bot, rank_bot, add_zero] at hrn
    rw [hrn]
    exact hℬ J

private lemma exists_linearIndependent_mem_fin_of_le_rank {K : Type*} [DivisionRing K] :
    ∀ (n : ℕ) {E : Type*} [AddCommGroup E] [Module K E] (𝒜 : Fin n → Submodule K E),
      (∀ J : Finset (Fin n), (#J : Cardinal) ≤ Module.rank K ↥(⨆ i ∈ J, 𝒜 i)) →
      ∃ x : Fin n → E, LinearIndependent K x ∧ ∀ i, x i ∈ 𝒜 i
  | 0, E, _, _, 𝒜, _ =>
    ⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ Fin.elim0 i⟩
  | n + 1, E, _, _, 𝒜, hRado => by
    let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
    let ℬ : Fin n → Submodule K E := fun j ↦ 𝒜 j.succ
    have hℬ : ∀ J : Finset (Fin n), (#J : Cardinal) ≤ Module.rank K ↥(⨆ j ∈ J, ℬ j) := by
      intro J
      have h := hRado (J.map emb)
      rwa [Finset.card_map, biSup_map_embedding] at h
    obtain ⟨J_max, hJ_max_crit, hJ_max_sub⟩ := exists_max_crit_fin ℬ hℬ
    set W_max : Submodule K E := ⨆ j ∈ J_max, ℬ j
    have hnot_le : ¬ 𝒜 0 ≤ W_max := by
      intro hle
      have h0notMem : (0 : Fin (n + 1)) ∉ J_max.map emb := by
        simp [emb]
      have hins := hRado (insert 0 (J_max.map emb))
      rw [Finset.card_insert_of_notMem h0notMem, Finset.card_map, Finset.iSup_insert,
        biSup_map_embedding] at hins
      have hsup : 𝒜 0 ⊔ W_max = W_max := sup_of_le_right hle
      change ((#J_max + 1 : ℕ) : Cardinal) ≤ Module.rank K ↥(𝒜 0 ⊔ W_max) at hins
      rw [hsup, hJ_max_crit] at hins
      have hnat : #J_max + 1 ≤ #J_max := Nat.cast_le.mp hins
      omega
    obtain ⟨v₀, hv₀_mem, hv₀_notMem⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hv₀_notMem (h0 ▸ W_max.zero_mem)
    set L : Submodule K E := Submodule.span K {v₀}
    set q : E →ₗ[K] E ⧸ L := L.mkQ
    let ℬ' : Fin n → Submodule K (E ⧸ L) := fun j ↦ (ℬ j).map q
    have hℬ' : ∀ J : Finset (Fin n), (#J : Cardinal) ≤ Module.rank K ↥(⨆ j ∈ J, ℬ' j) :=
      quotient_rado_bound_aux ℬ hℬ hJ_max_sub hv₀_notMem
    obtain ⟨y, hy_li, hy_mem⟩ := exists_linearIndependent_mem_fin_of_le_rank n ℬ' hℬ'
    have hex : ∀ j : Fin n, ∃ x : E, x ∈ ℬ j ∧ q x = y j :=
      fun j ↦ Submodule.mem_map.mp (hy_mem j)
    choose x' hx'_mem hx'_q using hex
    have hqx' : q ∘ x' = y := funext hx'_q
    have hx'_li : LinearIndependent K x' :=
      LinearIndependent.of_comp q (hqx'.symm ▸ hy_li)
    have hv₀_not_span : v₀ ∉ Submodule.span K (Set.range x') := by
      intro hv_span
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv_span
      have hq0 : q v₀ = 0 :=
        (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self v₀)
      have hsum : ∑ j : Fin n, c j • y j = 0 := by
        have h1 := congrArg q hc
        simpa [map_sum, map_smul, hx'_q, hq0] using h1
      have hc0 : ∀ j : Fin n, c j = 0 := Fintype.linearIndependent_iff.mp hy_li c hsum
      apply hv₀_ne
      simpa [hc0] using hc.symm
    refine ⟨Fin.cons v₀ x', hx'_li.finCons hv₀_not_span, ?_⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa using hv₀_mem
    · intro j
      simpa [ℬ] using hx'_mem j

/-- **Rado's Independent Transversal Theorem for Subspaces** (`Module.rank` formulation): a finite
family `𝒜 : ι → Submodule K E` of submodules over a division ring `K` admits a linearly
independent transversal `x : ι → E` with `∀ i, x i ∈ 𝒜 i` if and only if every subset
`J : Finset ι` satisfies `(#J : Cardinal) ≤ Module.rank K ↥(⨆ i ∈ J, 𝒜 i)`. -/
theorem exists_linearIndependent_mem_iff_le_rank {K : Type*} [DivisionRing K] {E : Type*}
    [AddCommGroup E] [Module K E] {ι : Type*} [Finite ι] (𝒜 : ι → Submodule K E) :
    (∃ x : ι → E, LinearIndependent K x ∧ ∀ i, x i ∈ 𝒜 i) ↔
      ∀ J : Finset ι, (#J : Cardinal) ≤ Module.rank K ↥(⨆ i ∈ J, 𝒜 i) := by
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨x, hx_li, hx_mem⟩ J
    set W : Submodule K E := ⨆ i ∈ J, 𝒜 i
    let y : ↥J → ↥W :=
      fun j ↦ ⟨x j.1, IsConcreteLE.le_iff.mp (le_iSup₂_of_le j.1 j.2 le_rfl) (hx_mem j.1)⟩
    have hy_li : LinearIndependent K y := by
      have hcomp : W.subtype ∘ y = x ∘ Subtype.val := rfl
      exact LinearIndependent.of_comp W.subtype
        (hcomp.symm ▸ hx_li.comp Subtype.val Subtype.val_injective)
    have hcard := hy_li.cardinal_lift_le_rank
    simpa using hcard
  · intro hRado
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hFin : ∀ J : Finset (Fin (Fintype.card ι)),
        (#J : Cardinal) ≤ Module.rank K ↥(⨆ i ∈ J, 𝒜 (e i)) := by
      intro J
      have h := hRado (J.map e.toEmbedding)
      rwa [Finset.card_map, biSup_map_embedding] at h
    obtain ⟨y, hy_li, hy_mem⟩ :=
      exists_linearIndependent_mem_fin_of_le_rank (Fintype.card ι) (fun i ↦ 𝒜 (e i)) hFin
    refine ⟨y ∘ e.symm, (linearIndependent_equiv e.symm).mpr hy_li, fun i ↦ ?_⟩
    simpa [Function.comp_apply] using hy_mem (e.symm i)

end RadoRank

section RadoFinrank

private lemma finiteDimensional_biSup_of_all {K E ι : Type*} [DivisionRing K] [AddCommGroup E]
    [Module K E] (𝒜 : ι → Submodule K E) [∀ i, FiniteDimensional K (𝒜 i)] (J : Finset ι) :
    FiniteDimensional K ↥(⨆ i ∈ J, 𝒜 i) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), 𝒜 i) = ⊥ := by simp
    rw [hbot]
    infer_instance
  | insert i₀ J _ ih =>
    rw [Finset.iSup_insert]
    infer_instance

/-- Finite-dimensional `Module.finrank` specialization of Rado's independent transversal theorem
assuming each individual subspace `𝒜 i` is finite-dimensional, without requiring the ambient space
`E` to be finite-dimensional. -/
theorem exists_linearIndependent_mem_iff_le_finrank_of_finiteDimensional {K : Type*}
    [DivisionRing K] {E : Type*} [AddCommGroup E] [Module K E] {ι : Type*} [Finite ι]
    (𝒜 : ι → Submodule K E) [∀ i, FiniteDimensional K (𝒜 i)] :
    (∃ x : ι → E, LinearIndependent K x ∧ ∀ i, x i ∈ 𝒜 i) ↔
      ∀ J : Finset ι, #J ≤ Module.finrank K ↥(⨆ i ∈ J, 𝒜 i) := by
  rw [exists_linearIndependent_mem_iff_le_rank]
  refine forall_congr' fun J ↦ ?_
  have : FiniteDimensional K ↥(⨆ i ∈ J, 𝒜 i) := finiteDimensional_biSup_of_all 𝒜 J
  rw [← Module.finrank_eq_rank K ↥(⨆ i ∈ J, 𝒜 i), Nat.cast_le]

/-- Finite-dimensional `Module.finrank` specialization of Rado's independent transversal theorem
on a finite-dimensional ambient space `E`. -/
theorem exists_linearIndependent_mem_iff_le_finrank {K : Type*} [DivisionRing K] {E : Type*}
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] {ι : Type*} [Finite ι]
    (𝒜 : ι → Submodule K E) :
    (∃ x : ι → E, LinearIndependent K x ∧ ∀ i, x i ∈ 𝒜 i) ↔
      ∀ J : Finset ι, #J ≤ Module.finrank K ↥(⨆ i ∈ J, 𝒜 i) :=
  exists_linearIndependent_mem_iff_le_finrank_of_finiteDimensional 𝒜

end RadoFinrank

section DualIntersectionEnlargement

/-- The dual annihilator of a finite indexed intersection of subspaces equals the indexed supremum
of their dual annihilators. -/
theorem dualAnnihilator_biInf {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]
    {ι : Type*} (J : Finset ι) (𝒜 : ι → Submodule K E) :
    (⨅ i ∈ J, 𝒜 i).dualAnnihilator = ⨆ i ∈ J, (𝒜 i).dualAnnihilator := by
  rw [iInf_subtype', Subspace.dualAnnihilator_iInf_eq]
  exact le_antisymm (iSup_le fun j ↦ le_iSup₂_of_le j.1 j.2 le_rfl)
    (iSup₂_le fun i hi ↦ le_iSup (fun j : {x // x ∈ J} ↦ (𝒜 j.1).dualAnnihilator) ⟨i, hi⟩)

private lemma dualCoannihilator_span_singleton_eq_ker {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] (φ : Module.Dual K E) :
    (Submodule.span K {φ}).dualCoannihilator = LinearMap.ker φ := by
  apply SetLike.coe_injective
  rw [Submodule.coe_dualCoannihilator_span]
  ext x
  simp

/-- **Dual Intersection Enlargement Theorem**: in a finite-dimensional vector space `E` over a
field `K`, a finite family of subspaces `𝒜 : ι → Submodule K E` satisfies
`Module.finrank K ↥(⨅ i ∈ J, 𝒜 i) + #J ≤ Module.finrank K E` for every `J : Finset ι` if and only
if there exists a family of subspaces `ℬ : ι → Submodule K E` with `∀ i, 𝒜 i ≤ ℬ i` attaining
exact codimension `Module.finrank K ↥(⨅ i ∈ J, ℬ i) + #J = Module.finrank K E` for every
`J : Finset ι`. -/
theorem exists_le_finrank_biInf_eq {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {ι : Type*} [Finite ι] (𝒜 : ι → Submodule K E) :
    (∀ J : Finset ι, Module.finrank K ↥(⨅ i ∈ J, 𝒜 i) + #J ≤ Module.finrank K E) ↔
      ∃ ℬ : ι → Submodule K E, (∀ i, 𝒜 i ≤ ℬ i) ∧
        ∀ J : Finset ι, Module.finrank K ↥(⨅ i ∈ J, ℬ i) + #J = Module.finrank K E := by
  constructor
  · intro hcodim
    have hRado : ∀ J : Finset ι,
        #J ≤ Module.finrank K ↥(⨆ i ∈ J, (𝒜 i).dualAnnihilator) := by
      intro J
      rw [← dualAnnihilator_biInf J 𝒜]
      have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq (⨅ i ∈ J, 𝒜 i)
      have hJ := hcodim J
      omega
    obtain ⟨φ, hφ_li, hφ_mem⟩ :=
      (exists_linearIndependent_mem_iff_le_finrank (fun i ↦ (𝒜 i).dualAnnihilator)).mpr hRado
    refine ⟨fun i ↦ LinearMap.ker (φ i), fun i x hx ↦ ?_, fun J ↦ ?_⟩
    · exact (Submodule.mem_dualAnnihilator (φ i)).mp (hφ_mem i) x hx
    · set Φ : Submodule K (Module.Dual K E) := ⨆ i ∈ J, Submodule.span K {φ i}
      have hco : Φ.dualCoannihilator = ⨅ i ∈ J, LinearMap.ker (φ i) := by
        simp only [Φ, Submodule.dualCoannihilator_iSup_eq,
          dualCoannihilator_span_singleton_eq_ker]
      have hspan : Φ = Submodule.span K (Set.range fun j : ↥J ↦ φ j.1) := by
        refine le_antisymm (iSup₂_le fun i hi ↦ ?_) ?_
        · rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
        · rw [Submodule.span_le]
          rintro _ ⟨⟨i, hi⟩, rfl⟩
          exact (Submodule.span_singleton_le_iff_mem (φ i) Φ).mp
            (le_iSup₂ (f := fun i (_ : i ∈ J) ↦ Submodule.span K {φ i}) i hi)
      have hφJ_li : LinearIndependent K (fun j : ↥J ↦ φ j.1) :=
        hφ_li.comp Subtype.val Subtype.val_injective
      have hfrΦ : Module.finrank K ↥Φ = #J := by
        rw [hspan, finrank_span_eq_card hφJ_li, Fintype.card_coe]
      have hco_dim := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
      rw [hco, hfrΦ, add_comm] at hco_dim
      exact hco_dim
  · rintro ⟨ℬ, hle, heq⟩ J
    have hmono : Module.finrank K ↥(⨅ i ∈ J, 𝒜 i) ≤ Module.finrank K ↥(⨅ i ∈ J, ℬ i) :=
      Submodule.finrank_mono (iInf₂_mono fun i _ ↦ hle i)
    have hJ := heq J
    omega

/-- Equivalence form of the dual intersection enlargement theorem phrased with `ℤ`-valued
subtraction `(Module.finrank K E : ℤ) - #J`. -/
theorem exists_le_finrank_biInf_eq_sub_iff {K : Type*} [Field K] {E : Type*} [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] {ι : Type*} [Finite ι] (𝒜 : ι → Submodule K E) :
    (∀ J : Finset ι,
        (Module.finrank K ↥(⨅ i ∈ J, 𝒜 i) : ℤ) ≤ (Module.finrank K E : ℤ) - #J) ↔
      ∃ ℬ : ι → Submodule K E, (∀ i, 𝒜 i ≤ ℬ i) ∧
        ∀ J : Finset ι,
          (Module.finrank K ↥(⨅ i ∈ J, ℬ i) : ℤ) = (Module.finrank K E : ℤ) - #J := by
  have h_lhs :
      (∀ J : Finset ι,
        (Module.finrank K ↥(⨅ i ∈ J, 𝒜 i) : ℤ) ≤ (Module.finrank K E : ℤ) - #J) ↔
      (∀ J : Finset ι, Module.finrank K ↥(⨅ i ∈ J, 𝒜 i) + #J ≤ Module.finrank K E) :=
    forall_congr' fun _ ↦ by omega
  rw [h_lhs, exists_le_finrank_biInf_eq]
  refine exists_congr fun ℬ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ ?_
  omega

/-- Implication form of the dual intersection enlargement theorem phrased with `ℤ`-valued
subtraction `(Module.finrank K E : ℤ) - #J`. -/
theorem exists_le_finrank_biInf_eq_sub {K : Type*} [Field K] {E : Type*} [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] {ι : Type*} [Finite ι] (𝒜 : ι → Submodule K E) :
    (∀ J : Finset ι,
        (Module.finrank K ↥(⨅ i ∈ J, 𝒜 i) : ℤ) ≤ (Module.finrank K E : ℤ) - #J) →
      ∃ ℬ : ι → Submodule K E, (∀ i, 𝒜 i ≤ ℬ i) ∧
        ∀ J : Finset ι,
          (Module.finrank K ↥(⨅ i ∈ J, ℬ i) : ℤ) = (Module.finrank K E : ℤ) - #J :=
  (exists_le_finrank_biInf_eq_sub_iff 𝒜).mp

end DualIntersectionEnlargement

section ConcreteWitnesses

/-- Non-vacuity witness on `Fin 3 → ℚ`: the pair of distinct coordinate lines spanned by the first
two standard basis vectors simultaneously admits a linearly independent transversal and admits a
strict enlargement `𝒜 i < ℬ i` to hyperplanes achieving exact intersection codimension
`Module.finrank ℚ ↥(⨅ i ∈ J, ℬ i) + #J = 3` for every `J : Finset (Fin 2)`. -/
theorem exists_linearIndependent_and_biInf_enlargement_fin3_rat :
    ∃ 𝒜 : Fin 2 → Submodule ℚ (Fin 3 → ℚ),
      (∃ x : Fin 2 → (Fin 3 → ℚ), LinearIndependent ℚ x ∧ ∀ i, x i ∈ 𝒜 i) ∧
      (∃ ℬ : Fin 2 → Submodule ℚ (Fin 3 → ℚ), (∀ i, 𝒜 i < ℬ i) ∧
        ∀ J : Finset (Fin 2), Module.finrank ℚ ↥(⨅ i ∈ J, ℬ i) + #J = 3) := by
  let v : Fin 2 → (Fin 3 → ℚ) := fun i ↦ Pi.single i.castSucc 1
  let 𝒜 : Fin 2 → Submodule ℚ (Fin 3 → ℚ) := fun i ↦ Submodule.span ℚ {v i}
  have hv_ne : ∀ i : Fin 2, v i ≠ 0 := by
    intro i h0
    have h1 : v i i.castSucc = 0 := congrFun h0 i.castSucc
    simp [v] at h1
  have hfr𝒜 : ∀ i : Fin 2, Module.finrank ℚ ↥(𝒜 i) = 1 :=
    fun i ↦ finrank_span_singleton (hv_ne i)
  have hv_li : LinearIndependent ℚ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hi := congrFun hc i.castSucc
    fin_cases i <;> simpa [Fin.sum_univ_two, v] using hi
  have h_inf_bot : 𝒜 0 ⊓ 𝒜 1 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx.2
    have ha0 : a = 0 := by
      have h0 : (a • v 0) 0 = (b • v 1) 0 := congrFun (ha.trans hb.symm) 0
      simpa [v] using h0
    simpa [ha0] using ha.symm
  have hfrE : Module.finrank ℚ (Fin 3 → ℚ) = 3 := Module.finrank_fin_fun ℚ
  have hcodim : ∀ J : Finset (Fin 2),
      Module.finrank ℚ ↥(⨅ i ∈ J, 𝒜 i) + #J ≤ Module.finrank ℚ (Fin 3 → ℚ) := by
    intro J
    rw [hfrE]
    by_cases h0 : (0 : Fin 2) ∈ J
    · by_cases h1 : (1 : Fin 2) ∈ J
      · have hle : (⨅ i ∈ J, 𝒜 i) ≤ 𝒜 0 ⊓ 𝒜 1 :=
          le_inf (biInf_le 𝒜 h0) (biInf_le 𝒜 h1)
        have hbot : (⨅ i ∈ J, 𝒜 i) = ⊥ := le_bot_iff.mp (hle.trans_eq h_inf_bot)
        have hcard : #J ≤ 2 := (Finset.card_le_univ J).trans_eq (Fintype.card_fin 2)
        rw [hbot, finrank_bot]
        omega
      · have hJ : J = {0} := by
          ext j
          fin_cases j <;> simp [h0, h1]
        rw [hJ, Finset.iInf_singleton, Finset.card_singleton, hfr𝒜 0]
        omega
    · by_cases h1 : (1 : Fin 2) ∈ J
      · have hJ : J = {1} := by
          ext j
          fin_cases j <;> simp [h0, h1]
        rw [hJ, Finset.iInf_singleton, Finset.card_singleton, hfr𝒜 1]
        omega
      · have hJ : J = ∅ := by
          ext j
          fin_cases j <;> simp [h0, h1]
        rw [hJ, Finset.card_empty, add_zero]
        exact (Submodule.finrank_le _).trans_eq hfrE
  obtain ⟨ℬ, hle, heq⟩ := (exists_le_finrank_biInf_eq 𝒜).mp hcodim
  refine ⟨𝒜, ⟨v, hv_li, fun i ↦ Submodule.mem_span_singleton_self (v i)⟩, ℬ, ?_, ?_⟩
  · intro i
    refine lt_of_le_of_ne (hle i) fun heqi ↦ ?_
    have hBi := heq {i}
    rw [Finset.iInf_singleton, Finset.card_singleton, hfrE, ← heqi, hfr𝒜 i] at hBi
    omega
  · intro J
    simpa [hfrE] using heq J

/-- Negative sharpness witness on `Fin 3 → ℚ`: a pair of identical one-dimensional lines satisfies
the singleton dimension bound `1 = Module.finrank ℚ ↥(𝒜 i)` for each index individually, yet
violates Rado's condition on `J = Finset.univ` (`Module.finrank ℚ ↥(⨆ i ∈ J, 𝒜 i) = 1 < 2 = #J`)
and therefore admits no linearly independent transversal. -/
theorem not_exists_linearIndependent_duplicate_line_fin3_rat :
    ∃ 𝒜 : Fin 2 → Submodule ℚ (Fin 3 → ℚ),
      (∀ i, Module.finrank ℚ ↥(𝒜 i) = 1) ∧
      Module.finrank ℚ ↥(⨆ i ∈ (Finset.univ : Finset (Fin 2)), 𝒜 i) <
        #(Finset.univ : Finset (Fin 2)) ∧
      ¬ ∃ x : Fin 2 → (Fin 3 → ℚ), LinearIndependent ℚ x ∧ ∀ i, x i ∈ 𝒜 i := by
  let e₀ : Fin 3 → ℚ := Pi.single 0 1
  have he₀ : e₀ ≠ 0 := by
    intro h0
    have h1 : e₀ 0 = 0 := congrFun h0 0
    simp [e₀] at h1
  let L : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ {e₀}
  let 𝒜 : Fin 2 → Submodule ℚ (Fin 3 → ℚ) := fun _ ↦ L
  have hfrL : Module.finrank ℚ ↥L = 1 := finrank_span_singleton he₀
  have hsup : (⨆ i ∈ (Finset.univ : Finset (Fin 2)), 𝒜 i) = L := by
    refine le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) ?_
    exact le_iSup₂_of_le 0 (Finset.mem_univ 0) le_rfl
  have hlt :
      Module.finrank ℚ ↥(⨆ i ∈ (Finset.univ : Finset (Fin 2)), 𝒜 i) <
        #(Finset.univ : Finset (Fin 2)) := by
    rw [hsup, hfrL]
    decide
  refine ⟨𝒜, fun _ ↦ hfrL, hlt, ?_⟩
  rw [exists_linearIndependent_mem_iff_le_finrank 𝒜]
  intro hRado
  exact Nat.lt_irrefl _ (hlt.trans_le (hRado Finset.univ))

end ConcreteWitnesses

end Submodule
