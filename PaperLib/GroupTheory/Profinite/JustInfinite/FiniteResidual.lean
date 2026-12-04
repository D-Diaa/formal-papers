module

public import PaperLib.GroupTheory.AsymptoticRigidity.BurnsideQuotient
public import PaperLib.GroupTheory.Profinite.JustInfinite.Basic
public import PaperLib.GroupTheory.Subgroup.VirtuallyAbelian
public import Mathlib.GroupTheory.Commensurable
public import Mathlib.GroupTheory.FiniteIndexNormalSubgroup
public import Mathlib.GroupTheory.Subgroup.Centralizer

import PaperLib.GroupTheory.Finite.Fitting
import PaperLib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Commutator.Finite
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree
import TauCeti.GroupTheory.Finiteness
import TauCeti.GroupTheory.QuotientGroup.Simple

/-!
# Finite Residual, Non-Abelian CRT, and Wilson's Basal Complementation

This module develops the finite-residual, virtually-abelian, and centralizer/basal complementation
components of Wilson's structure theory for arbitrary just infinite groups (building on
`Group.finiteResidual` from `PaperLib.GroupTheory.MarkedGroup.Orderable`,
`Group.eq_top_of_finiteIndex_subgroup_finiteResidual` from
`PaperLib.GroupTheory.AsymptoticRigidity.BurnsideQuotient`, and
`QuotientGroup.isSimpleGroup_iff_isMaximalNormal` from `PaperLib.GroupTheory.Subgroup.Simple`).

## Main definitions

* `PaperLib.Group.nonabelianCrtMulEquiv`: the non-abelian Chinese Remainder Theorem isomorphism
  `R ≃* ∀ i : Fin k, R ⧸ M i` for pairwise distinct maximal proper normal subgroups with
  non-commutative quotients and trivial intersection.

## Main results

All declarations below live in namespace `PaperLib.Group`:

* Finite residual and non-residually-finite just infinite groups:
  `PaperLib.Group.IsJustInfinite.finiteIndex_finiteResidual`,
  `PaperLib.Group.FG.exists_maximal_normal_subgroup`,
  `PaperLib.Group.nonabelian_crt_surjective`,
  `PaperLib.Group.IsJustInfinite.finiteResidual_mulEquiv_pi_isSimpleGroup`,
  `IsJustInfinite.exists_normal_finiteIndex_mulEquiv_pi_isSimpleGroup_of_not_residuallyFinite`.
* Virtually abelian just infinite groups:
  `IsJustInfinite.exists_normal_finiteIndex_mulEquiv_pi_multiplicative_int_of_isVirtuallyAbelian`,
  `IsJustInfinite.exists_normal_finiteIndex_mulEquiv_pi_ulift_int_of_isVirtuallyAbelian`,
  `PaperLib.Group.IsJustInfinite.residuallyFinite_of_isVirtuallyAbelian`.
* Wilson's basal subgroup and complementation theory:
  `PaperLib.Group.finite_of_fg_torsion_and_finiteIndex_center`,
  `PaperLib.Group.IsJustInfinite.centralizer_eq_bot_of_normal_of_ne_bot`,
  `PaperLib.Group.IsJustInfinite.centralizer_eq_bot_of_finiteIndex`,
  `PaperLib.Group.normalizer_conj_smul`,
  `PaperLib.Group.normalizer_le_normalizer_centralizer`,
  `PaperLib.Group.le_centralizer_of_normal_subgroupOf_of_inf_eq_bot`,
  `PaperLib.Group.IsJustInfinite.eq_bot_of_finite_of_finiteIndex_normalizer`,
  `PaperLib.Group.IsJustInfinite.eq_bot_of_finite_of_normal_finiteIndex`,
  `PaperLib.Group.IsJustInfinite.eq_bot_of_isMulCommutative_of_normal_finiteIndex`,
  `PaperLib.Group.IsJustInfinite.eq_bot_of_isMulCommutative_of_finiteIndex_normalizer`,
  `PaperLib.Group.exists_basal_subgroup`,
  `PaperLib.Group.IsJustInfinite.inf_centralizer_in_normal_eq_bot`,
  `PaperLib.Group.IsJustInfinite.finiteIndex_sup_centralizer_in_normal`,
  `PaperLib.Group.sup_inf_assoc_of_le_of_le_normalizer`,
  `PaperLib.Group.IsJustInfinite.eq_inf_centralizer_of_isFiniteRelIndex`,
  `PaperLib.Group.IsJustInfinite.commensurable_inf_centralizer_of_isFiniteRelIndex`.

## References

* J. S. Wilson, *Groups with every proper quotient finite*, Math. Proc. Cambridge Philos. Soc.
  **69** (1971), 373–391. DOI: 10.1017/S0305004100046818.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Grad. Texts in Math. **80**,
  Springer, New York, 1996. DOI: 10.1007/978-1-4419-8594-1.
* J. S. Wilson, *On Just Infinite Abstract and Profinite Groups*, in *New Horizons in pro-p
  Groups*, Progr. Math. **184**, Birkhäuser Boston, 2000, pp. 181–203.
  DOI: 10.1007/978-1-4612-1380-2_5.
-/

public section

universe u

open scoped Pointwise commutatorElement

namespace PaperLib.Group

open _root_.Group

/-! ### 1. Finite Residual, Maximal Normal Subgroups, and Non-Abelian CRT -/

section FiniteResidual

/-- In a non-residually-finite just infinite group `G`, `Group.finiteResidual G` has finite
index in `G`. -/
theorem IsJustInfinite.finiteIndex_finiteResidual {G : Type*} [Group G] [IsJustInfinite G]
    (hnrf : ¬ ResiduallyFinite G) : (finiteResidual G).FiniteIndex := by
  have hne : finiteResidual G ≠ ⊥ := fun h0 ↦
    hnrf (finiteResidual_eq_bot_iff.mp h0)
  exact IsJustInfinite.finiteIndex_of_normal_of_ne_bot inferInstance hne

end FiniteResidual

section MaximalNormalAndCRT

private lemma exists_upperBound_mem_of_finset {α ι : Type*} [Preorder α] {c : Set α}
    (hne : c.Nonempty) (hdir : DirectedOn (· ≤ ·) c) (S : Finset ι) (f : ι → α)
    (hf : ∀ x ∈ S, f x ∈ c) : ∃ M ∈ c, ∀ x ∈ S, f x ≤ M := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hy, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨M₁, hM₁_mem, hM₁_ub⟩ := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    have hfa : f a ∈ c := hf a (Finset.mem_insert_self a s)
    obtain ⟨M, hM_mem, hfa_M, hM₁_M⟩ := hdir (f a) hfa M₁ hM₁_mem
    refine ⟨M, hM_mem, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hfa_M
    · exact (hM₁_ub x hxs).trans hM₁_M

/-- Any nontrivial finitely generated group admits a maximal proper normal subgroup. -/
theorem FG.exists_maximal_normal_subgroup {G : Type*} [Group G] [_root_.Group.FG G]
    [Nontrivial G] :
    ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊤ ∧
      ∀ K : Subgroup G, K.Normal → M ≤ K → K = M ∨ K = ⊤ := by
  obtain ⟨S, hS_gen⟩ := _root_.Group.isMulFG_iff.mp (inferInstance : _root_.Group.FG G)
  let P : Set (Subgroup G) := { N : Subgroup G | N.Normal ∧ N ≠ ⊤ }
  have hbot_mem : (⊥ : Subgroup G) ∈ P := ⟨inferInstance, bot_ne_top⟩
  obtain ⟨M, -, hM_mem, hM_max⟩ := zorn_le_nonempty₀ P (fun c hc hchain y hy ↦ by
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ⟨Subgroup.sSup_normal c fun N hN ↦ (hc hN).1, fun htop ↦ ?_⟩,
      fun z hz ↦ le_sSup hz⟩
    have hsub_chain : ∀ s ∈ S, ∃ N ∈ c, s ∈ N := fun s _ ↦ by
      have hm : s ∈ (sSup c : Subgroup G) := htop ▸ Subgroup.mem_top s
      rwa [Subgroup.mem_sSup_of_directedOn hne hchain.directedOn] at hm
    choose! f hf_c hf_mem using hsub_chain
    obtain ⟨M₀, hM₀_mem, hM₀_ub⟩ :=
      exists_upperBound_mem_of_finset hne hchain.directedOn S f hf_c
    have hS_le : (S : Set G) ⊆ M₀ := fun s hs ↦ hM₀_ub s hs (hf_mem s hs)
    have hM₀_top : M₀ = ⊤ := eq_top_iff.mpr (hS_gen ▸ Subgroup.closure_le M₀ |>.mpr hS_le)
    exact (hc hM₀_mem).2 hM₀_top) ⊥ hbot_mem
  refine ⟨M, hM_mem.1, hM_mem.2, fun K hK hMK ↦ ?_⟩
  by_cases hK_top : K = ⊤
  · exact Or.inr hK_top
  · exact Or.inl (le_antisymm (hM_max ⟨hK, hK_top⟩ hMK) hMK)

private lemma not_isMulCommutative_of_isSimpleGroup_of_infinite {L : Type*} [Group L]
    [IsSimpleGroup L] [Infinite L] : ¬ IsMulCommutative L := by
  intro hcomm
  let inst : CommGroup L := { (inferInstance : Group L) with mul_comm := mul_comm' }
  have hp : (Nat.card L).Prime := (@CommGroup.is_simple_iff_prime_card L inst).mp ‹_›
  exact (Nat.finite_of_card_ne_zero hp.ne_zero).false

private lemma normal_finset_biInf {R ι : Type*} [Group R] (s : Finset ι) (M : ι → Subgroup R)
    (hnorm : ∀ j, (M j).Normal) : (⨅ j ∈ s, M j).Normal := by
  rw [iInf_subtype']
  exact Subgroup.normal_iInf_normal fun j ↦ hnorm j.1

private lemma iInf_finset_not_le_of_maximal_normal {R : Type*} [Group R] {k : ℕ}
    {M : Fin k → Subgroup R} [∀ i, (M i).Normal]
    (hmax : ∀ i, M i ≠ ⊤ ∧ ∀ N : Subgroup R, N.Normal → M i ≤ N → N = M i ∨ N = ⊤)
    (hinj : Function.Injective M) (hnc : ∀ i, ¬ IsMulCommutative (R ⧸ M i)) :
    ∀ (s : Finset (Fin k)) (i : Fin k), i ∉ s → ¬ (⨅ j ∈ s, M j) ≤ M i := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro i _ hle
    simp only [Finset.notMem_empty, iInf_false, iInf_top, top_le_iff] at hle
    exact (hmax i).1 hle
  | @insert a s _ ih =>
    intro i hi hle
    have hia : i ≠ a := fun h ↦ hi (h ▸ Finset.mem_insert_self a s)
    have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
    rw [Finset.iInf_insert] at hle
    let A : Subgroup R := M a
    let B : Subgroup R := ⨅ j ∈ s, M j
    have hB_norm : B.Normal := normal_finset_biInf s M fun _ ↦ inferInstance
    have hA_top : M i ⊔ A = ⊤ := by
      rcases (hmax i).2 (M i ⊔ A) (Subgroup.sup_normal _ _) le_sup_left with heq | htop
      · exfalso
        have hAi : A ≤ M i := le_sup_right.trans heq.le
        rcases (hmax a).2 (M i) inferInstance hAi with heq' | htop'
        · exact hia (hinj heq')
        · exact (hmax i).1 htop'
      · exact htop
    have hB_top : M i ⊔ B = ⊤ := by
      rcases (hmax i).2 (M i ⊔ B) (Subgroup.sup_normal _ _) le_sup_left with heq | htop
      · exact (ih i his (le_sup_right.trans heq.le)).elim
      · exact htop
    have hcomm_le : _root_.commutator R ≤ M i := by
      rw [_root_.commutator_def]
      conv_lhs => rw [← hA_top]
      conv_lhs => arg 2; rw [hA_top, ← hB_top]
      rw [Subgroup.commutator_sup_left, Subgroup.commutator_sup_right,
        Subgroup.commutator_sup_right]
      refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
      · exact Subgroup.commutator_le_left (M i) (M i)
      · exact Subgroup.commutator_le_right A (M i)
      · exact Subgroup.commutator_le_left (M i) B
      · exact (Subgroup.commutator_le_inf A B).trans hle
    exact hnc i (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm_le)

/-- **Non-Abelian Chinese Remainder Theorem (surjectivity)**: for any finite family
`M : Fin k → Subgroup R` of pairwise distinct maximal proper normal subgroups of `R` whose
quotients `R ⧸ M i` are non-commutative, the diagonal quotient homomorphism
`R →* ∀ i : Fin k, R ⧸ M i` is surjective. -/
theorem nonabelian_crt_surjective {R : Type*} [Group R] {k : ℕ} (M : Fin k → Subgroup R)
    [∀ i, (M i).Normal]
    (hmax : ∀ i, M i ≠ ⊤ ∧ ∀ N : Subgroup R, N.Normal → M i ≤ N → N = M i ∨ N = ⊤)
    (hinj : Function.Injective M) (hnc : ∀ i, ¬ IsMulCommutative (R ⧸ M i)) :
    Function.Surjective (MonoidHom.pi fun i ↦ QuotientGroup.mk' (M i)) := by
  classical
  have hnot_le := iInf_finset_not_le_of_maximal_normal hmax hinj hnc
  have hcoord : ∀ (i : Fin k) (q : R ⧸ M i),
      ∃ r : R, QuotientGroup.mk' (M i) r = q ∧
        ∀ j : Fin k, j ≠ i → QuotientGroup.mk' (M j) r = 1 := fun i q ↦ by
    let B : Subgroup R := ⨅ j ∈ (Finset.univ.erase i), M j
    have hB_norm : B.Normal := normal_finset_biInf _ M fun _ ↦ inferInstance
    have hBi : ¬ B ≤ M i := hnot_le (Finset.univ.erase i) i (Finset.notMem_erase i _)
    have hsup : M i ⊔ B = ⊤ := by
      rcases (hmax i).2 (M i ⊔ B) (Subgroup.sup_normal _ _) le_sup_left with heq | htop
      · exact (hBi (le_sup_right.trans heq.le)).elim
      · exact htop
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (M i) q
    have hx_mem : x ∈ (M i ⊔ B : Subgroup R) := hsup ▸ Subgroup.mem_top x
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hx_mem
    obtain ⟨m, hm, b, hb, rfl⟩ := hx_mem
    refine ⟨b, ?_, fun j hj ↦ ?_⟩
    · have hm1 : QuotientGroup.mk' (M i) m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
      rw [map_mul, hm1, one_mul]
    · have hb_j : b ∈ M j :=
        (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hb j))
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      exact (QuotientGroup.eq_one_iff b).mpr hb_j
  intro f
  choose r hr_eq hr_one using fun i ↦ hcoord i (f i)
  refine ⟨(List.finRange k).map r |>.prod, funext fun i ↦ ?_⟩
  rw [MonoidHom.pi_apply, map_list_prod]
  have hlist : ((List.finRange k).map r).map (QuotientGroup.mk' (M i)) =
      (List.finRange k).map (fun j ↦ if j = i then f i else 1) := by
    rw [List.map_map]
    refine List.map_congr_left fun j _ ↦ ?_
    change QuotientGroup.mk' (M i) (r j) = if j = i then f i else 1
    by_cases hji : j = i
    · subst hji; simp [hr_eq]
    · simp only [hji, ↓reduceIte]
      exact hr_one j i (Ne.symm hji)
  rw [hlist]
  have hprod_ite : ∀ (l : List (Fin k)), l.Nodup → i ∈ l →
      (l.map fun j ↦ if j = i then f i else (1 : R ⧸ M i)).prod = f i := by
    intro l hl hmem
    induction l with
    | nil => cases hmem
    | cons hd tl ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp only [↓reduceIte]
        have hones : (tl.map fun j ↦ if j = i then f i else (1 : R ⧸ M i)).prod = 1 :=
          List.prod_eq_one fun x hx ↦ by
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
            have hne : j ≠ i := fun h ↦ hl.1 (h ▸ hj)
            simp [hne]
        rw [hones, mul_one]
      · have hne : hd ≠ i := fun h ↦ hl.1 (h ▸ htl)
        simp only [hne, ↓reduceIte, one_mul]
        exact ih hl.2 htl
  exact hprod_ite (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i)

/-- **Non-Abelian Chinese Remainder Theorem (isomorphism)**: if `M : Fin k → Subgroup R` is an
injective family of maximal proper normal subgroups of `R` with non-commutative quotients and
trivial intersection `⨅ i, M i = ⊥`, then `R ≃* ∀ i : Fin k, R ⧸ M i`. -/
@[expose]
noncomputable def nonabelianCrtMulEquiv {R : Type*} [Group R] {k : ℕ} (hk : 1 ≤ k)
    (M : Fin k → Subgroup R) [∀ i, (M i).Normal]
    (hmax : ∀ i, M i ≠ ⊤ ∧ ∀ N : Subgroup R, N.Normal → M i ≤ N → N = M i ∨ N = ⊤)
    (hinj : Function.Injective M) (hnc : ∀ i, ¬ IsMulCommutative (R ⧸ M i))
    (hinf : (⨅ i, M i) = ⊥) :
    R ≃* ∀ i : Fin k, R ⧸ M i := by
  let _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let φ : R →* ∀ i : Fin k, R ⧸ M i := MonoidHom.pi fun i ↦ QuotientGroup.mk' (M i)
  have hsurj : Function.Surjective φ := nonabelian_crt_surjective M hmax hinj hnc
  have hinj_φ : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff, ← hinf]
    intro r hr
    exact Subgroup.mem_iInf.mpr fun i ↦ (QuotientGroup.eq_one_iff r).mp (congrFun hr i)
  exact MulEquiv.ofBijective φ ⟨hinj_φ, hsurj⟩

/-- **Structure of the finite residual in non-residually-finite just infinite groups**: if `G`
is just infinite and not residually finite, then `Group.finiteResidual G` is isomorphic to a
finite direct power `Fin k → L` (`k ≥ 1`) of an infinite simple group `L`. -/
theorem IsJustInfinite.finiteResidual_mulEquiv_pi_isSimpleGroup {G : Type u} [Group G]
    [hG : IsJustInfinite G] (hnrf : ¬ ResiduallyFinite G) :
    ∃ (k : ℕ) (L : Type u),
      1 ≤ k ∧ ∃ (_ : Group L), IsSimpleGroup L ∧ Infinite L ∧
        Nonempty (finiteResidual G ≃* (Fin k → L)) := by
  classical
  let R : Subgroup G := finiteResidual G
  have hR_norm : R.Normal := inferInstance
  have hR_ne_bot : R ≠ ⊥ := fun h0 ↦ hnrf (finiteResidual_eq_bot_iff.mp h0)
  have hR_fi : R.FiniteIndex := IsJustInfinite.finiteIndex_finiteResidual hnrf
  have hR_inf : Infinite R := IsJustInfinite.infinite_of_normal_of_ne_bot hR_norm hR_ne_bot
  let T : Type u := G ⧸ R
  have : Finite T := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype T := Fintype.ofFinite T
  let autoR : G →* MulAut R :=
    { toFun := fun g ↦
        { toFun := fun x ↦ ⟨g * x.1 * g⁻¹, hR_norm.conj_mem x.1 x.2 g⟩
          invFun := fun x ↦ ⟨g⁻¹ * x.1 * g, by simpa using hR_norm.conj_mem x.1 x.2 g⁻¹⟩
          left_inv := fun x ↦ Subtype.ext (by group)
          right_inv := fun x ↦ Subtype.ext (by group)
          map_mul' := fun x y ↦ Subtype.ext (by simp [mul_assoc]) }
      map_one' := MulEquiv.ext fun x ↦ Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ MulEquiv.ext fun x ↦ Subtype.ext (by simp [mul_assoc]) }
  have hautoR_inner : ∀ (M : Subgroup R) [M.Normal] (r : R),
      M.map (autoR r.1).toMonoidHom = M := fun M _ r ↦ by
    have heq : autoR r.1 = MulAut.conj r := MulEquiv.ext fun _ ↦ rfl
    rw [heq, MulEquiv.toMonoidHom_eq_coe, Subgroup.Normal.map_conj_eq M r]
  have hconj_well_def : ∀ (M : Subgroup R) [M.Normal] (g : G),
      M.map (autoR g).toMonoidHom =
        M.map (autoR (Quotient.out (QuotientGroup.mk g : T))).toMonoidHom := fun M _ g ↦ by
    let q : T := QuotientGroup.mk g
    let r : R := ⟨(Quotient.out q)⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq' q)⟩
    have hcomp : (autoR g).toMonoidHom =
        (autoR (Quotient.out q)).toMonoidHom.comp (autoR r.1).toMonoidHom := by
      ext1 x; simp [r]
    rw [hcomp, ← Subgroup.map_map, hautoR_inner M r]
  have hiInf_conj_eq_bot : ∀ (M : Subgroup R) [M.Normal], M ≠ ⊤ →
      (⨅ q : T, M.map (autoR (Quotient.out q)).toMonoidHom) = ⊥ := fun M _ hM_ne ↦ by
    let I : Subgroup R := ⨅ q : T, M.map (autoR (Quotient.out q)).toMonoidHom
    let I' : Subgroup G := I.map R.subtype
    have hI'_norm : I'.Normal := ⟨by
      rintro _ ⟨⟨y, hyR⟩, hyI, rfl⟩ g
      refine ⟨⟨g * y * g⁻¹, hR_norm.conj_mem y hyR g⟩, Subgroup.mem_iInf.mpr fun q ↦ ?_, rfl⟩
      let q' : T := QuotientGroup.mk (g⁻¹ * Quotient.out q)
      have hy_q' : (⟨y, hyR⟩ : R) ∈ M.map (autoR (Quotient.out q')).toMonoidHom :=
        Subgroup.mem_iInf.mp hyI q'
      rw [← hconj_well_def M (g⁻¹ * Quotient.out q), Subgroup.mem_map] at hy_q'
      obtain ⟨m, hm, hmy⟩ := hy_q'
      refine ⟨m, hm, Subtype.ext ?_⟩
      have hmy_val : (g⁻¹ * Quotient.out q) * m.1 * (g⁻¹ * Quotient.out q)⁻¹ = y :=
        congrArg Subtype.val hmy
      change Quotient.out q * m.1 * (Quotient.out q)⁻¹ = g * y * g⁻¹
      rw [← hmy_val]; group⟩
    rcases hG.eq_bot_or_finiteIndex I' with hI'_bot | _
    · exact eq_bot_iff.mpr fun ⟨x, hxR⟩ hxI ↦ Subgroup.mem_bot.mpr <| Subtype.ext <|
        Subgroup.mem_bot.mp (hI'_bot ▸ (⟨⟨x, hxR⟩, hxI, rfl⟩ : x ∈ I'))
    · exfalso
      have hI_le_M : I ≤ M := by
        have hM1 : M.map (autoR (Quotient.out (QuotientGroup.mk (1 : G) : T))).toMonoidHom = M := by
          rw [← hconj_well_def M 1, map_one]; exact Subgroup.map_id M
        exact (iInf_le _ (QuotientGroup.mk (1 : G))).trans_eq hM1
      have hI_sub : I'.subgroupOf R = I := Subgroup.ext fun ⟨x, hxR⟩ ↦
        ⟨fun ⟨_, hzI, hzx⟩ ↦ R.subtype_injective hzx ▸ hzI, fun hxI ↦ ⟨⟨x, hxR⟩, hxI, rfl⟩⟩
      have : I.FiniteIndex := hI_sub ▸ (inferInstance : (I'.subgroupOf R).FiniteIndex)
      have : M.FiniteIndex := Subgroup.finiteIndex_of_le hI_le_M
      exact hM_ne (eq_top_of_finiteIndex_subgroup_finiteResidual M)
  obtain ⟨x₀, hx₀_ne⟩ : ∃ x₀ : R, x₀ ≠ 1 := exists_ne 1
  let P : Set (Subgroup R) := { M : Subgroup R | M.Normal ∧ M ≠ ⊤ }
  have hbot_mem : (⊥ : Subgroup R) ∈ P := ⟨inferInstance, bot_ne_top⟩
  obtain ⟨M₀, -, hM₀_mem, hM₀_max⟩ := zorn_le_nonempty₀ P (fun c hc hchain y hy ↦ by
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ⟨Subgroup.sSup_normal c fun M hM ↦ (hc hM).1, fun htop ↦ ?_⟩,
      fun z hz ↦ le_sSup hz⟩
    have hsub_chain : ∀ q : T, ∃ M ∈ c, (autoR (Quotient.out q)).symm x₀ ∈ M := fun q ↦ by
      have hx_mem : (autoR (Quotient.out q)).symm x₀ ∈ (sSup c : Subgroup R) :=
        htop ▸ Subgroup.mem_top _
      rwa [Subgroup.mem_sSup_of_directedOn hne hchain.directedOn] at hx_mem
    choose! f hf_c hf_mem using hsub_chain
    obtain ⟨M_ub, hM_ub_mem, hM_ub_top⟩ :=
      exists_upperBound_mem_of_finset hne hchain.directedOn (Finset.univ : Finset T) f
        (fun q _ ↦ hf_c q)
    have _ : M_ub.Normal := (hc hM_ub_mem).1
    have hx₀_in_I : x₀ ∈ ⨅ q : T, M_ub.map (autoR (Quotient.out q)).toMonoidHom :=
      Subgroup.mem_iInf.mpr fun q ↦ ⟨(autoR (Quotient.out q)).symm x₀,
        hM_ub_top q (Finset.mem_univ q) (hf_mem q), by simp⟩
    rw [hiInf_conj_eq_bot M_ub (hc hM_ub_mem).2, Subgroup.mem_bot] at hx₀_in_I
    exact hx₀_ne hx₀_in_I) ⊥ hbot_mem
  have hM₀_norm : M₀.Normal := hM₀_mem.1
  have hM₀_ne_top : M₀ ≠ ⊤ := hM₀_mem.2
  have hM₀_max' : ∀ K : Subgroup R, K.Normal → M₀ ≤ K → K = M₀ ∨ K = ⊤ := fun K hK hMK ↦ by
    by_cases hK_top : K = ⊤
    · exact Or.inr hK_top
    · exact Or.inl (le_antisymm (hM₀_max ⟨hK, hK_top⟩ hMK) hMK)
  have hQ_simple : IsSimpleGroup (R ⧸ M₀) :=
    QuotientGroup.isSimpleGroup_iff_isMaximalNormal.mpr ⟨hM₀_norm, hM₀_ne_top, hM₀_max'⟩
  have hQ_inf : Infinite (R ⧸ M₀) := by
    rw [← not_finite_iff_infinite]
    intro _
    have : M₀.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact hM₀_ne_top (eq_top_of_finiteIndex_subgroup_finiteResidual M₀)
  let conjSub : T → Subgroup R := fun q ↦ M₀.map (autoR (Quotient.out q)).toMonoidHom
  let S_fin : Finset (Subgroup R) := (Set.finite_range conjSub).toFinset
  have hM₀_mem_S : M₀ ∈ S_fin := (Set.Finite.mem_toFinset _).mpr ⟨QuotientGroup.mk (1 : G), by
    dsimp only [conjSub]
    rw [← hconj_well_def M₀ 1]
    ext x; simp [autoR]⟩
  have hk_pos : 1 ≤ S_fin.card := Finset.card_pos.mpr ⟨M₀, hM₀_mem_S⟩
  let eFin : Fin S_fin.card ≃ S_fin := S_fin.equivFin.symm
  let M_fam : Fin S_fin.card → Subgroup R := fun i ↦ (eFin i).1
  have hM_fam_inj : Function.Injective M_fam := fun _ _ hij ↦ eFin.injective (Subtype.ext hij)
  have hM_fam_equiv : ∀ i, ∃ φ : MulAut R, M_fam i = M₀.map φ.toMonoidHom := fun i ↦ by
    obtain ⟨q, hq⟩ := (Set.Finite.mem_toFinset _).mp (eFin i).2
    exact ⟨autoR (Quotient.out q), hq.symm⟩
  have hM_fam_norm : ∀ i, (M_fam i).Normal := fun i ↦ by
    obtain ⟨φ, hφ⟩ := hM_fam_equiv i
    exact hφ ▸ φ.normal_map_iff.mpr hM₀_norm
  have hM_fam_max : ∀ i, M_fam i ≠ ⊤ ∧
      ∀ N : Subgroup R, N.Normal → M_fam i ≤ N → N = M_fam i ∨ N = ⊤ := fun i ↦ by
    obtain ⟨φ, hφ⟩ := hM_fam_equiv i
    refine ⟨fun htop ↦ hM₀_ne_top (Subgroup.map_injective (f := φ.toMonoidHom) φ.injective
        (by rw [← hφ, htop, Subgroup.map_top_of_surjective _ φ.surjective])), fun N hN hle ↦ ?_⟩
    rcases hM₀_max' (N.comap φ.toMonoidHom) (hN.comap _)
        (Subgroup.map_le_iff_le_comap.mp (hφ ▸ hle)) with heq | htop
    · exact Or.inl (by rw [← Subgroup.map_comap_eq_self_of_surjective (f := φ.toMonoidHom)
        φ.surjective N, heq, hφ])
    · exact Or.inr (by rw [← Subgroup.map_comap_eq_self_of_surjective (f := φ.toMonoidHom)
        φ.surjective N, htop, Subgroup.map_top_of_surjective _ φ.surjective])
  have hquot_equiv : ∀ i, Nonempty ((R ⧸ M₀) ≃* (R ⧸ M_fam i)) := fun i ↦ by
    obtain ⟨φ, hφ⟩ := hM_fam_equiv i
    let f : R →* R ⧸ M_fam i := (QuotientGroup.mk' (M_fam i)).comp φ.toMonoidHom
    have hf_surj : Function.Surjective f :=
      (QuotientGroup.mk'_surjective (M_fam i)).comp φ.surjective
    have hf_ker : f.ker = M₀ := Subgroup.ext fun x ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, hφ, Subgroup.mem_map]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ φ.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)⟩
  have hM_fam_nc : ∀ i, ¬ IsMulCommutative (R ⧸ M_fam i) := fun i ⟨⟨hcomm⟩⟩ ↦ by
    obtain ⟨e⟩ := hquot_equiv i
    exact not_isMulCommutative_of_isSimpleGroup_of_infinite (L := R ⧸ M₀)
      ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, hcomm])⟩⟩
  have hinf_eq_bot : (⨅ i, M_fam i) = ⊥ := by
    rw [← hiInf_conj_eq_bot M₀ hM₀_ne_top]
    apply le_antisymm
    · refine le_iInf fun q ↦ ?_
      let i : Fin S_fin.card := eFin.symm ⟨conjSub q, (Set.Finite.mem_toFinset _).mpr ⟨q, rfl⟩⟩
      exact (iInf_le M_fam i).trans_eq (by simp [M_fam, i, conjSub])
    · refine le_iInf fun i ↦ ?_
      obtain ⟨q, hq⟩ := (Set.Finite.mem_toFinset _).mp (eFin i).2
      exact (iInf_le conjSub q).trans_eq hq
  let crtEquiv := nonabelianCrtMulEquiv hk_pos M_fam hM_fam_max hM_fam_inj hM_fam_nc hinf_eq_bot
  let piEquiv : (∀ i, R ⧸ M_fam i) ≃* (Fin S_fin.card → (R ⧸ M₀)) :=
    MulEquiv.piCongrRight fun i ↦ (Classical.choice (hquot_equiv i)).symm
  exact ⟨S_fin.card, R ⧸ M₀, hk_pos, inferInstance, hQ_simple, hQ_inf, ⟨crtEquiv.trans piEquiv⟩⟩

/-- **Structure of non-residually-finite just infinite groups**: if `G` is just infinite and not
residually finite, then `G` possesses a normal finite-index subgroup `N` (namely `finiteResidual G`)
isomorphic to a finite direct power `Fin k → L` (`k ≥ 1`) of an infinite simple group `L`. -/
theorem IsJustInfinite.exists_normal_finiteIndex_mulEquiv_pi_isSimpleGroup_of_not_residuallyFinite
    {G : Type u} [Group G] [IsJustInfinite G] (hnrf : ¬ ResiduallyFinite G) :
    ∃ (k : ℕ) (N : Subgroup G) (L : Type u),
      1 ≤ k ∧ N.Normal ∧ N.FiniteIndex ∧
        ∃ (_ : Group L), IsSimpleGroup L ∧ Infinite L ∧ Nonempty (N ≃* (Fin k → L)) := by
  obtain ⟨k, L, hk, instL, hsimple, hinf, e⟩ :=
    IsJustInfinite.finiteResidual_mulEquiv_pi_isSimpleGroup hnrf
  exact ⟨k, finiteResidual G, L, hk, inferInstance,
    IsJustInfinite.finiteIndex_finiteResidual hnrf, instL, hsimple, hinf, e⟩

end MaximalNormalAndCRT

/-! ### 2. Virtually Abelian Just Infinite Groups -/

section VirtuallyAbelianCase

namespace IsJustInfinite

/-- **Structure of virtually abelian just infinite groups**: every virtually abelian just infinite
group `G` contains a normal finite-index subgroup `N` isomorphic to `Fin k → Multiplicative ℤ` for
some `k ≥ 1`. -/
theorem exists_normal_finiteIndex_mulEquiv_pi_multiplicative_int_of_isVirtuallyAbelian
    {G : Type*} [Group G] [IsJustInfinite G] (hva : IsVirtuallyAbelian G) :
    ∃ (k : ℕ) (N : Subgroup G),
      1 ≤ k ∧ N.Normal ∧ N.FiniteIndex ∧ Nonempty (N ≃* (Fin k → Multiplicative ℤ)) := by
  obtain ⟨A, hA_norm, hA_fi, hA_comm⟩ := hva.exists_normal_finiteIndex_isMulCommutative
  have hA_ne_bot : A ≠ ⊥ := fun hbot ↦ by
    have hbot_fi : (⊥ : Subgroup G).FiniteIndex := hbot ▸ hA_fi
    have : Finite G := Subgroup.finiteIndex_bot_iff.mp hbot_fi
    exact not_finite G
  obtain ⟨a, haA, ha_ne⟩ : ∃ a ∈ A, a ≠ (1 : G) := by
    by_contra hnone; push Not at hnone
    exact hA_ne_bot (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hnone x hx))
  let T := G ⧸ A
  have : Finite T := Subgroup.finite_quotient_of_finiteIndex
  have hconjA : ∀ g : G, g * a * g⁻¹ =
      Quotient.out (QuotientGroup.mk g : T) * a *
        (Quotient.out (QuotientGroup.mk g : T))⁻¹ := fun g ↦ by
    let q : T := QuotientGroup.mk g
    let r : A := ⟨(Quotient.out q)⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq' q)⟩
    have hcomm_val : ((Quotient.out q)⁻¹ * g) * a = a * ((Quotient.out q)⁻¹ * g) :=
      congrArg Subtype.val (hA_comm.is_comm.comm r ⟨a, haA⟩)
    have hr_conj : ((Quotient.out q)⁻¹ * g) * a * ((Quotient.out q)⁻¹ * g)⁻¹ = a := by
      rw [hcomm_val, mul_inv_cancel_right]
    calc
      g * a * g⁻¹ = Quotient.out q * (((Quotient.out q)⁻¹ * g) * a *
          ((Quotient.out q)⁻¹ * g)⁻¹) * (Quotient.out q)⁻¹ := by group
      _ = Quotient.out q * a * (Quotient.out q)⁻¹ := by rw [hr_conj]
  let S : Set G := Set.range fun q : T ↦ Quotient.out q * a * (Quotient.out q)⁻¹
  have hS_fin : S.Finite := Set.finite_range _
  let N : Subgroup G := Subgroup.closure S
  have hN_le_A : N ≤ A := (Subgroup.closure_le A).mpr <| by
    rintro _ ⟨q, rfl⟩; exact hA_norm.conj_mem a haA (Quotient.out q)
  have hN_norm : N.Normal := ⟨fun x hx g ↦
    (Subgroup.closure_le (N.comap (MulAut.conj g).toMonoidHom) |>.mpr <| by
      rintro _ ⟨q, rfl⟩
      change g * (Quotient.out q * a * (Quotient.out q)⁻¹) * g⁻¹ ∈ N
      rw [show g * (Quotient.out q * a * (Quotient.out q)⁻¹) * g⁻¹ =
          (g * Quotient.out q) * a * (g * Quotient.out q)⁻¹ by group, hconjA]
      exact Subgroup.subset_closure ⟨QuotientGroup.mk (g * Quotient.out q), rfl⟩) hx⟩
  have ha_mem_N : a ∈ N := by
    let q₁ : T := QuotientGroup.mk (1 : G)
    have h1 : Quotient.out q₁ * a * (Quotient.out q₁)⁻¹ ∈ N :=
      Subgroup.subset_closure ⟨q₁, rfl⟩
    rwa [← hconjA 1, one_mul, inv_one, mul_one] at h1
  have hN_ne_bot : N ≠ ⊥ := fun h0 ↦ ha_ne (Subgroup.mem_bot.mp (h0 ▸ ha_mem_N))
  have hN_fi : N.FiniteIndex := IsJustInfinite.finiteIndex_of_normal_of_ne_bot hN_norm hN_ne_bot
  let SN : Set N := N.subtype ⁻¹' S
  have hSN_fin : SN.Finite := hS_fin.preimage N.subtype_injective.injOn
  have hSN_gen : Subgroup.closure SN = ⊤ := eq_top_iff.mpr fun ⟨x, hxN⟩ _ ↦ by
    have hle : N ≤ (Subgroup.closure SN).map N.subtype :=
      (Subgroup.closure_le _).mpr fun y hyS ↦
        ⟨⟨y, Subgroup.subset_closure hyS⟩, Subgroup.subset_closure hyS, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hle hxN
    exact (N.subtype_injective hzx : z = ⟨x, hxN⟩) ▸ hz
  have hN_fg : _root_.Group.FG N := _root_.Group.fg_iff.mpr ⟨SN, hSN_gen, hSN_fin⟩
  let instComm : CommGroup N :=
    { (inferInstance : Group N) with
      mul_comm := fun x y ↦ Subtype.ext <|
        show x.1 * y.1 = y.1 * x.1 from
          congrArg Subtype.val (hA_comm.is_comm.comm ⟨x.1, hN_le_A x.2⟩ ⟨y.1, hN_le_A y.2⟩) }
  let T_sub : Subgroup N := @CommGroup.torsion N instComm
  have hT_fin : Finite T_sub := @TauCeti.CommGroup.finite_torsion_of_fg N instComm hN_fg
  let T_G : Subgroup G := T_sub.map N.subtype
  have hTG_norm : T_G.Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    obtain ⟨⟨y, hyN⟩, hyT, rfl⟩ := hx
    refine ⟨⟨g * y * g⁻¹, hN_norm.conj_mem y hyN g⟩, ?_, rfl⟩
    have hy_ord : IsOfFinOrder (⟨y, hyN⟩ : N) := hyT
    rw [isOfFinOrder_iff_pow_eq_one] at hy_ord
    obtain ⟨m, hm_pos, hm1⟩ := hy_ord
    change IsOfFinOrder (⟨g * y * g⁻¹, hN_norm.conj_mem y hyN g⟩ : N)
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨m, hm_pos, Subtype.ext ?_⟩
    have hm1_val : y ^ m = 1 := congrArg Subtype.val hm1
    change (g * y * g⁻¹) ^ m = 1
    rw [conj_pow, hm1_val, mul_one, mul_inv_cancel]
  have hT_eq_bot : T_sub = ⊥ := by
    have hTG_bot : T_G = ⊥ := IsJustInfinite.eq_bot_of_normal_of_finite hTG_norm
      (Finite.of_equiv T_sub (T_sub.equivMapOfInjective N.subtype N.subtype_injective).toEquiv)
    exact eq_bot_iff.mpr fun ⟨x, hxN⟩ hxT ↦ Subgroup.mem_bot.mpr <| Subtype.ext <|
      Subgroup.mem_bot.mp (hTG_bot ▸ (⟨⟨x, hxN⟩, hxT, rfl⟩ : x ∈ T_G))
  have hN_tf : @IsMulTorsionFree N _ :=
    (@CommGroup.isMulTorsionFree_iff_torsion_eq_bot N instComm).mpr hT_eq_bot
  obtain ⟨S_fg, hS_fg⟩ := _root_.Group.isMulFG_iff.mp hN_fg
  obtain ⟨k, _, ⟨e₁⟩⟩ :=
    @CommGroup.equiv_multiplicative_fin_int_of_isMulTorsionFree N instComm hN_tf S_fg hS_fg
  let e₂ : Multiplicative (Fin k → ℤ) ≃* (Fin k → Multiplicative ℤ) :=
    { toFun := fun v i ↦ Multiplicative.ofAdd (Multiplicative.toAdd v i)
      invFun := fun f ↦ Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd (f i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have : Finite N := Finite.of_equiv _ (e₁.trans e₂).symm.toEquiv
    exact (IsJustInfinite.infinite_of_normal_of_ne_bot hN_norm hN_ne_bot).false
  exact ⟨k, N, hk_pos, hN_norm, hN_fi, ⟨e₁.trans e₂⟩⟩

end IsJustInfinite

/-- Universe-lifted corollary of
`IsJustInfinite.exists_normal_finiteIndex_mulEquiv_pi_multiplicative_int_of_isVirtuallyAbelian`,
producing `ULift (Multiplicative ℤ)` in the same universe as `G`. -/
theorem IsJustInfinite.exists_normal_finiteIndex_mulEquiv_pi_ulift_int_of_isVirtuallyAbelian
    {G : Type u} [Group G] [IsJustInfinite G] (hva : IsVirtuallyAbelian G) :
    ∃ (k : ℕ) (N : Subgroup G),
      1 ≤ k ∧ N.Normal ∧ N.FiniteIndex ∧
        Nonempty (N ≃* (Fin k → ULift.{u} (Multiplicative ℤ))) := by
  obtain ⟨k, N, hk, hN_norm, hN_fi, ⟨e⟩⟩ :=
    IsJustInfinite.exists_normal_finiteIndex_mulEquiv_pi_multiplicative_int_of_isVirtuallyAbelian
      hva
  let eLift : (Fin k → Multiplicative ℤ) ≃* (Fin k → ULift.{u} (Multiplicative ℤ)) :=
    MulEquiv.piCongrRight fun _ ↦ MulEquiv.ulift.symm
  exact ⟨k, N, hk, hN_norm, hN_fi, ⟨e.trans eLift⟩⟩

/-- Every virtually abelian just infinite group is residually finite. -/
theorem IsJustInfinite.residuallyFinite_of_isVirtuallyAbelian {G : Type*} [Group G]
    [IsJustInfinite G] (hva : IsVirtuallyAbelian G) : ResiduallyFinite G := by
  obtain ⟨k, N, _, _, hN_fi, ⟨e⟩⟩ :=
    IsJustInfinite.exists_normal_finiteIndex_mulEquiv_pi_multiplicative_int_of_isVirtuallyAbelian
      hva
  refine residuallyFinite_iff_forall_finiteIndex.mpr fun g hg ↦ ?_
  have hgN : g ∈ N := N.normalCore_le (hg N.normalCore)
  suffices h1 : (⟨g, hgN⟩ : N) = 1 from congrArg Subtype.val h1
  apply e.injective; rw [map_one]; ext i
  by_contra hne
  let z : ℤ := Multiplicative.toAdd (e ⟨g, hgN⟩ i)
  have hz : z ≠ 0 := fun h0 ↦ hne (Multiplicative.toAdd.injective (by simp [z, h0]))
  let m : ℕ := z.natAbs + 1
  have _ : NeZero m := ⟨Nat.succ_ne_zero _⟩
  let φ : N →* Multiplicative (ZMod m) :=
    (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod m))).comp
      ((Pi.evalMonoidHom (fun _ : Fin k ↦ Multiplicative ℤ) i).comp e.toMonoidHom)
  have _ : (φ.ker.map N.subtype).FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    have : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero hN_fi.index_ne_zero⟩
  obtain ⟨x, hxker, hxg⟩ := hg (φ.ker.map N.subtype)
  have hx_eq : x = ⟨g, hgN⟩ := Subtype.ext hxg
  rw [hx_eq] at hxker
  have hmod : (z : ZMod m) = 0 := by
    simpa [φ, z] using congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hxker)
  have hm_dvd : m ∣ z.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z m).mp hmod)
  exact Nat.lt_le_asymm (Nat.lt_succ_self z.natAbs) (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hm_dvd)

end VirtuallyAbelianCase

/-! ### 3. Wilson's Basal Subgroup and Complementation Theory -/

section WilsonBasalAndComplementation

/-- **Schur + Torsion Abelianization Finiteness**: any group `Q` generated by a finite set `S` of
finite-order elements whose center `Subgroup.center Q` has finite index in `Q` is finite. -/
theorem finite_of_fg_torsion_and_finiteIndex_center {Q : Type*} [Group Q]
    {S : Set Q} (hS_fin : S.Finite) (hS_gen : Subgroup.closure S = ⊤)
    (hS_tor : ∀ s ∈ S, IsOfFinOrder s) [(Subgroup.center Q).FiniteIndex] :
    Finite Q := by
  classical
  have hQ_fg : _root_.Group.FG Q := _root_.Group.fg_iff.mpr ⟨S, hS_gen, hS_fin⟩
  have hcommSet_fin : Finite (commutatorSet Q) := by
    let f : (Q ⧸ Subgroup.center Q) × (Q ⧸ Subgroup.center Q) → commutatorSet Q := fun p ↦
      ⟨⁅Quotient.out p.1, Quotient.out p.2⁆, _, _, rfl⟩
    have hf_surj : Function.Surjective f := fun ⟨_, a, b, rfl⟩ ↦ by
      let qa : Q ⧸ Subgroup.center Q := QuotientGroup.mk a
      let qb : Q ⧸ Subgroup.center Q := QuotientGroup.mk b
      let za : Subgroup.center Q :=
        ⟨(Quotient.out qa)⁻¹ * a, QuotientGroup.eq.mp (Quotient.out_eq' qa)⟩
      let zb : Subgroup.center Q :=
        ⟨(Quotient.out qb)⁻¹ * b, QuotientGroup.eq.mp (Quotient.out_eq' qb)⟩
      refine ⟨(qa, qb), Subtype.ext ?_⟩
      dsimp only [f]
      have hcomm1 : Quotient.out qb * za.1 = za.1 * Quotient.out qb :=
        Subgroup.mem_center_iff.mp za.2 _
      have hcomm2 : (za.1⁻¹ * (Quotient.out qa)⁻¹) * zb.1 =
          zb.1 * (za.1⁻¹ * (Quotient.out qa)⁻¹) :=
        Subgroup.mem_center_iff.mp zb.2 _
      rw [show a = Quotient.out qa * za.1 by simp [za],
        show b = Quotient.out qb * zb.1 by simp [zb]]
      simp only [commutatorElement_def, mul_inv_rev]
      calc
        Quotient.out qa * Quotient.out qb * (Quotient.out qa)⁻¹ * (Quotient.out qb)⁻¹
          = Quotient.out qa * (Quotient.out qb * za.1) * (za.1⁻¹ * (Quotient.out qa)⁻¹) *
              (zb.1 * zb.1⁻¹) * (Quotient.out qb)⁻¹ := by group
        _ = Quotient.out qa * (za.1 * Quotient.out qb) *
              ((za.1⁻¹ * (Quotient.out qa)⁻¹) * zb.1) * zb.1⁻¹ * (Quotient.out qb)⁻¹ := by
              rw [hcomm1]; group
        _ = (Quotient.out qa * za.1) * (Quotient.out qb * zb.1) *
              (za.1⁻¹ * (Quotient.out qa)⁻¹) * (zb.1⁻¹ * (Quotient.out qb)⁻¹) := by
              rw [hcomm2]; group
    have : Finite (Q ⧸ Subgroup.center Q) := Subgroup.finite_quotient_of_finiteIndex
    exact Finite.of_surjective f hf_surj
  have hcomm_fin : Finite (_root_.commutator Q) := inferInstance
  let π := QuotientGroup.mk' (_root_.commutator Q)
  let A := Q ⧸ _root_.commutator Q
  have hA_fg : _root_.Group.FG A := QuotientGroup.fg (_root_.commutator Q)
  let instCommA : CommGroup A := { (inferInstance : Group A) with mul_comm := mul_comm' }
  let TA : Subgroup A := @CommGroup.torsion A instCommA
  have hTA_fin : Finite TA := @TauCeti.CommGroup.finite_torsion_of_fg A instCommA hA_fg
  have hTA_top : TA = ⊤ := by
    rw [eq_top_iff, ← Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective _),
      ← hS_gen, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨s, hs, rfl⟩
    exact π.isOfFinOrder (hS_tor s hs)
  have : Finite A :=
    Finite.of_equiv TA ((MulEquiv.subgroupCongr hTA_top).trans Subgroup.topEquiv).toEquiv
  have hcomm_fi : (_root_.commutator Q).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact (_root_.commutator Q).finite_iff_finite_and_finiteIndex.mpr ⟨hcomm_fin, hcomm_fi⟩

/-- In a non-virtually-abelian just infinite group `G`, the centralizer of any nontrivial normal
subgroup `N` is trivial. -/
theorem IsJustInfinite.centralizer_eq_bot_of_normal_of_ne_bot {G : Type*} [Group G]
    [hG : IsJustInfinite G] (hva : ¬ IsVirtuallyAbelian G) {N : Subgroup G}
    (hN_norm : N.Normal) (hN_ne : N ≠ ⊥) :
    Subgroup.centralizer (N : Set G) = ⊥ := by
  let C := Subgroup.centralizer (N : Set G)
  have hC_norm : C.Normal := Subgroup.normal_centralizer
  rcases hG.eq_bot_or_finiteIndex C with hbot | hC_fi
  · exact hbot
  · exfalso
    have hN_fi : N.FiniteIndex := IsJustInfinite.finiteIndex_of_normal_of_ne_bot hN_norm hN_ne
    let A : Subgroup G := N ⊓ C
    have hA_comm : IsMulCommutative A := ⟨⟨fun a b ↦ Subtype.ext (a.2.2 b.1 b.2.1).symm⟩⟩
    exact hva ⟨A, hA_comm, inferInstance⟩

/-- In a non-virtually-abelian just infinite group `G`, the centralizer of any finite-index
subgroup `M` is trivial. -/
theorem IsJustInfinite.centralizer_eq_bot_of_finiteIndex {G : Type*} [Group G]
    [IsJustInfinite G] (hva : ¬ IsVirtuallyAbelian G) (M : Subgroup G) [M.FiniteIndex] :
    Subgroup.centralizer (M : Set G) = ⊥ := by
  let K : Subgroup G := M.normalCore
  have hK_fi : K.FiniteIndex := inferInstance
  have hK_ne : K ≠ ⊥ := fun h0 ↦
    have : Finite G := Subgroup.finiteIndex_bot_iff.mp (h0 ▸ hK_fi)
    not_finite G
  exact le_bot_iff.mp <| (Subgroup.centralizer_le M.normalCore_le).trans_eq
    (IsJustInfinite.centralizer_eq_bot_of_normal_of_ne_bot hva inferInstance hK_ne)

private lemma finiteIndex_centralizer_of_finite_of_normalizer_finiteIndex {G : Type*} [Group G]
    (H : Subgroup G) [Finite H] [(Subgroup.normalizer (H : Set G)).FiniteIndex] :
    (Subgroup.centralizer (H : Set G)).FiniteIndex := by
  have : Finite (MulAut H) :=
    Finite.of_injective (fun φ : MulAut H ↦ (φ : H → H)) DFunLike.coe_injective
  have hker_fi : H.normalizerMonoidHom.ker.FiniteIndex := Subgroup.finiteIndex_ker _
  rw [H.normalizerMonoidHom_ker] at hker_fi
  let N_H : Subgroup G := Subgroup.normalizer (H : Set G)
  let C_H : Subgroup G := Subgroup.centralizer (H : Set G)
  have hinf_fi : (N_H ⊓ C_H).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index (inf_le_left : N_H ⊓ C_H ≤ N_H)]
    have hsub_eq : (N_H ⊓ C_H).subgroupOf N_H = C_H.subgroupOf N_H := by
      ext x; simp [N_H, C_H]
    rw [show (N_H ⊓ C_H).relIndex N_H = (C_H.subgroupOf N_H).index from
      congrArg Subgroup.index hsub_eq]
    exact mul_ne_zero hker_fi.index_ne_zero (inferInstance : N_H.FiniteIndex).index_ne_zero⟩
  exact Subgroup.finiteIndex_of_le (inf_le_right : N_H ⊓ C_H ≤ C_H)

/-- Conjugation preserves normalizers: `N_G(g H g⁻¹) = g N_G(H) g⁻¹`. -/
theorem normalizer_conj_smul {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    Subgroup.normalizer (MulAut.conj g • H : Subgroup G) =
      MulAut.conj g • Subgroup.normalizer (H : Set G) := by
  ext z
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv, Subgroup.mem_normalizer_iff_map_conj_eq]
  change MulAut.conj z • (MulAut.conj g • H) = MulAut.conj g • H ↔
    MulAut.conj (g⁻¹ * z * g) • H = H
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (fun S : Subgroup G ↦ MulAut.conj g⁻¹ • S) h
    simpa [← mul_smul, ← map_inv, ← map_mul, mul_assoc] using h'
  · have h' := congrArg (fun S : Subgroup G ↦ MulAut.conj g • S) h
    simpa [← mul_smul, ← map_inv, ← map_mul, mul_assoc] using h'

/-- Every element normalizing `H` also normalizes `Subgroup.centralizer (H : Set G)`. -/
theorem normalizer_le_normalizer_centralizer {G : Type*} [Group G] (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) ≤
      Subgroup.normalizer (Subgroup.centralizer (H : Set G) : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  have hg' : MulAut.conj g • H = H := Subgroup.mem_normalizer_iff_map_conj_eq.mp hg
  have hginv : MulAut.conj g⁻¹ • H = H :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp ((Subgroup.normalizer (H : Set G)).inv_mem hg)
  ext x
  rw [Subgroup.mem_map]
  refine ⟨?_, fun hx ↦ ⟨g⁻¹ * x * g, ?_, by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩⟩
  · rintro ⟨c, hc, rfl⟩
    refine Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
    have hm := Subgroup.smul_mem_pointwise_smul y (MulAut.conj g⁻¹) H hy
    rw [hginv] at hm
    have hcomm := Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * y * g)
      (by simpa [MulAut.conj_apply] using hm)
    change y * (g * c * g⁻¹) = (g * c * g⁻¹) * y
    calc
      y * (g * c * g⁻¹) = g * ((g⁻¹ * y * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * y * g)) * g⁻¹ := by rw [hcomm]
      _ = (g * c * g⁻¹) * y := by group
  · refine Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
    have hm := Subgroup.smul_mem_pointwise_smul y (MulAut.conj g) H hy
    rw [hg'] at hm
    have hcomm := Subgroup.mem_centralizer_iff.mp hx (g * y * g⁻¹)
      (by simpa [MulAut.conj_apply] using hm)
    calc
      y * (g⁻¹ * x * g) = g⁻¹ * ((g * y * g⁻¹) * x) * g := by group
      _ = g⁻¹ * (x * (g * y * g⁻¹)) * g := by rw [hcomm]
      _ = (g⁻¹ * x * g) * y := by group

/-- Two subgroups `A, C ≤ N` normalized by `N` with `A ⊓ C = ⊥` commute elementwise. -/
theorem le_centralizer_of_normal_subgroupOf_of_inf_eq_bot {G : Type*} [Group G]
    {N A C : Subgroup G} (hAN : A ≤ N) (hCN : C ≤ N)
    (hAn : (A.subgroupOf N).Normal) (hCn : (C.subgroupOf N).Normal) (hdisj : A ⊓ C = ⊥) :
    A ≤ Subgroup.centralizer (C : Set G) := by
  intro x hx
  refine Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
  have hxN : x ∈ N := hAN hx
  have hyN : y ∈ N := hCN hy
  have hcA : y * x * y⁻¹ * x⁻¹ ∈ A :=
    A.mul_mem (hAn.conj_mem ⟨x, hxN⟩ hx ⟨y, hyN⟩) (A.inv_mem hx)
  have hcC : y * x * y⁻¹ * x⁻¹ ∈ C := by
    have hconj := hCn.conj_mem ⟨y, hyN⟩⁻¹ ((C.subgroupOf N).inv_mem hy) ⟨x, hxN⟩
    rw [show y * x * y⁻¹ * x⁻¹ = y * (x * y⁻¹ * x⁻¹) by group]
    exact C.mul_mem hy hconj
  have hc_mem : y * x * y⁻¹ * x⁻¹ ∈ A ⊓ C := ⟨hcA, hcC⟩
  rwa [hdisj, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hc_mem

/-- In a just infinite group `G`, any finite subgroup `H` whose normalizer has finite index in `G`
is trivial. -/
theorem IsJustInfinite.eq_bot_of_finite_of_finiteIndex_normalizer {G : Type*} [Group G]
    [IsJustInfinite G] {H : Subgroup G}
    [(Subgroup.normalizer (H : Set G)).FiniteIndex] (hH_fin : Finite H) : H = ⊥ := by
  let T := G ⧸ Subgroup.normalizer (H : Set G)
  have : Finite T := Subgroup.finite_quotient_of_finiteIndex
  have hconj_eq : ∀ g : G,
      MulAut.conj g • H = MulAut.conj (Quotient.out (QuotientGroup.mk g : T)) • H := fun g ↦ by
    let q : T := QuotientGroup.mk g
    have hrel : (Quotient.out q)⁻¹ * g ∈ Subgroup.normalizer (H : Set G) :=
      QuotientGroup.eq.mp (Quotient.out_eq' q)
    have hfix : MulAut.conj ((Quotient.out q)⁻¹ * g) • H = H :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp hrel
    conv_lhs => rw [show g = Quotient.out q * ((Quotient.out q)⁻¹ * g) by group,
      map_mul, mul_smul, hfix]
  let S : Set G := ⋃ q : T, ((MulAut.conj (Quotient.out q) • H : Subgroup G) : Set G)
  have hS_fin : S.Finite := Set.finite_iUnion fun q ↦ by
    let Hq : Subgroup G := MulAut.conj (Quotient.out q) • H
    have : Finite Hq := Finite.of_equiv H (H.equivSMul (MulAut.conj (Quotient.out q))).toEquiv
    exact Set.toFinite (Hq : Set G)
  let K : Subgroup G := Subgroup.closure S
  have hH_le_K : H ≤ K := fun x hx ↦ by
    have hx1 : x ∈ (MulAut.conj (1 : G) • H : Subgroup G) := by simp [hx]
    rw [hconj_eq 1] at hx1
    exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨_, hx1⟩)
  have hK_norm : K.Normal := ⟨fun x hx g ↦
    (Subgroup.closure_le (K.comap (MulAut.conj g).toMonoidHom) |>.mpr fun y hy ↦ by
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hy
      change MulAut.conj g y ∈ K
      have hgy : MulAut.conj g y ∈ (MulAut.conj (g * Quotient.out q) • H : Subgroup G) := by
        rw [map_mul, mul_smul]
        exact Subgroup.smul_mem_pointwise_smul y (MulAut.conj g) _ hq
      rw [hconj_eq (g * Quotient.out q)] at hgy
      exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨_, hgy⟩)) hx⟩
  have hcent_eq :
      (⨅ q : T, Subgroup.centralizer ((MulAut.conj (Quotient.out q) • H : Subgroup G) : Set G)) =
        Subgroup.centralizer (K : Set G) := by
    rw [Subgroup.centralizer_closure S]
    ext x
    simp only [S, Subgroup.mem_iInf, Subgroup.mem_centralizer_iff, Set.mem_iUnion, SetLike.mem_coe]
    exact ⟨fun h y ⟨q, hq⟩ ↦ h q y hq, fun h q y hq ↦ h y ⟨q, hq⟩⟩
  have hcent_fi : (Subgroup.centralizer (K : Set G)).FiniteIndex := by
    rw [← hcent_eq]
    refine Subgroup.finiteIndex_iInf fun q ↦ ?_
    let Hq : Subgroup G := MulAut.conj (Quotient.out q) • H
    have : Finite Hq := Finite.of_equiv H (H.equivSMul (MulAut.conj (Quotient.out q))).toEquiv
    have : (Subgroup.normalizer (Hq : Set G)).FiniteIndex := by
      rw [normalizer_conj_smul]
      exact Subgroup.FiniteIndex.map_of_surjective _ (MulAut.conj (Quotient.out q)).surjective
    exact finiteIndex_centralizer_of_finite_of_normalizer_finiteIndex Hq
  let C_K : Subgroup K := (Subgroup.centralizer (K : Set G)).subgroupOf K
  have hZ_fi : (Subgroup.center K).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := C_K) fun ⟨x, _⟩ hxC ↦
      Subgroup.mem_center_iff.mpr fun ⟨y, hyK⟩ ↦ Subtype.ext (hxC y hyK)
  let SK : Set K := { x : K | x.1 ∈ S }
  have hSK_fin : SK.Finite := hS_fin.preimage Subtype.val_injective.injOn
  have hSK_gen : Subgroup.closure SK = ⊤ := eq_top_iff.mpr fun ⟨x, hxK⟩ _ ↦ by
    have hle : K ≤ (Subgroup.closure SK).map K.subtype := (Subgroup.closure_le _).mpr fun y hy ↦
      ⟨⟨y, Subgroup.subset_closure hy⟩, Subgroup.subset_closure hy, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hle hxK
    exact (K.subtype_injective hzx : z = ⟨x, hxK⟩) ▸ hz
  have hSK_tor : ∀ s ∈ SK, IsOfFinOrder s := fun s hs ↦ by
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hs
    let Hq : Subgroup G := MulAut.conj (Quotient.out q) • H
    have : Finite Hq := Finite.of_equiv H (H.equivSMul (MulAut.conj (Quotient.out q))).toEquiv
    have hy_ord : IsOfFinOrder (K.subtype s) :=
      Hq.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨s.1, hq⟩ : Hq))
    exact (K.subtype_injective.isOfFinOrder_iff (f := K.subtype) (x := s)).mp hy_ord
  have hK_fin : Finite K := finite_of_fg_torsion_and_finiteIndex_center hSK_fin hSK_gen hSK_tor
  exact le_bot_iff.mp (IsJustInfinite.eq_bot_of_normal_of_finite hK_norm hK_fin ▸ hH_le_K)

/-- In a just infinite group `G`, any finite subgroup `H` normalized by a finite-index subgroup
`N` (`H ≤ N` and `(H.subgroupOf N).Normal`) is trivial. -/
theorem IsJustInfinite.eq_bot_of_finite_of_normal_finiteIndex {G : Type*} [Group G]
    [IsJustInfinite G] {N H : Subgroup G} [N.FiniteIndex] (hHN : H ≤ N)
    (hH_norm : (H.subgroupOf N).Normal) (hH_fin : Finite H) : H = ⊥ :=
  have : (Subgroup.normalizer (H : Set G)).FiniteIndex :=
    Subgroup.finiteIndex_of_le (@Subgroup.le_normalizer_of_normal_subgroupOf _ _ H N hH_norm hHN)
  IsJustInfinite.eq_bot_of_finite_of_finiteIndex_normalizer hH_fin

/-- In a non-virtually-abelian just infinite group `G`, any commutative subgroup `H` normalized by
a normal finite-index subgroup `N` (`H ≤ N` and `(H.subgroupOf N).Normal`) is trivial. -/
theorem IsJustInfinite.eq_bot_of_isMulCommutative_of_normal_finiteIndex {G : Type*} [Group G]
    [IsJustInfinite G] (hva : ¬ IsVirtuallyAbelian G) {N H : Subgroup G}
    (hN_norm : N.Normal) [N.FiniteIndex] (hHN : H ≤ N)
    (hH_norm : (H.subgroupOf N).Normal) [IsMulCommutative H] : H = ⊥ := by
  classical
  have hN_le_norm : N ≤ Subgroup.normalizer (H : Set G) :=
    Subgroup.le_normalizer_of_normal_subgroupOf hHN
  let T := G ⧸ N
  have : Finite T := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype T := Fintype.ofFinite T
  let fN : T → Subgroup N := fun q ↦ (MulAut.conj (Quotient.out q) • H).subgroupOf N
  have hfN_conj : ∀ g : G, (MulAut.conj g • H).subgroupOf N = fN (QuotientGroup.mk g) := fun g ↦ by
    let q : T := QuotientGroup.mk g
    have hrel : (Quotient.out q)⁻¹ * g ∈ N := QuotientGroup.eq.mp (Quotient.out_eq' q)
    have hfix : MulAut.conj ((Quotient.out q)⁻¹ * g) • H = H :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (hN_le_norm hrel)
    dsimp only [fN]
    conv_lhs => rw [show g = Quotient.out q * ((Quotient.out q)⁻¹ * g) by group,
      map_mul, mul_smul, hfix]
  have hconj_le_N : ∀ g : G, MulAut.conj g • H ≤ N := fun g _ hx ↦ by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply] at hx
    simpa [mul_assoc] using hN_norm.conj_mem _ (hHN hx) g
  have hfN_norm : ∀ q : T, (fN q).Normal := fun q ↦ by
    let g₀ : G := Quotient.out q
    refine (Subgroup.normal_subgroupOf_iff_le_normalizer (hconj_le_N g₀)).mpr ?_
    rw [normalizer_conj_smul]
    have h := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g₀).mpr hN_le_norm
    rwa [Subgroup.Normal.conj_smul_eq_self g₀ N] at h
  have hfN_nil : ∀ q : T, _root_.Group.IsNilpotent (fN q) := fun q ↦ by
    let Hq : Subgroup G := MulAut.conj (Quotient.out q) • H
    have hHq_eq : (fN q).map N.subtype = Hq := by
      rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr (hconj_le_N _)]
    let e1 : fN q ≃* Hq := ((fN q).equivMapOfInjective N.subtype N.subtype_injective).trans
      (MulEquiv.subgroupCongr hHq_eq)
    let e2 : H ≃* Hq := H.equivSMul (MulAut.conj (Quotient.out q))
    have : IsMulCommutative (fN q) := ⟨⟨fun a b ↦ e1.injective <| by
      rw [map_mul, map_mul]
      exact e2.symm.injective (by simp only [map_mul]; exact mul_comm' _ _)⟩⟩
    exact CommGroup.isNilpotent
  let M_N : Subgroup N := ⨆ q ∈ (Finset.univ : Finset T), fN q
  have hMN_nil : _root_.Group.IsNilpotent M_N :=
    Subgroup.isNilpotent_biSup_of_normal Finset.univ fN (fun q _ ↦ hfN_norm q) fun q _ ↦ hfN_nil q
  let M : Subgroup G := M_N.map N.subtype
  have hH_le_M : H ≤ M := fun x hx ↦ ⟨⟨x, hHN hx⟩,
    le_biSup fN (Finset.mem_univ (QuotientGroup.mk (1 : G))) <| by
      rw [← hfN_conj 1, map_one, one_smul, Subgroup.mem_subgroupOf]; exact hx, rfl⟩
  have hM_norm : M.Normal := by
    have hM_eq : M = ⨆ q : T, MulAut.conj (Quotient.out q) • H := by
      rw [show M = M_N.map N.subtype from rfl, show M_N = ⨆ q : T, fN q by simp [M_N],
        Subgroup.map_iSup]
      exact iSup_congr fun q ↦ by
        rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr (hconj_le_N _)]
    rw [hM_eq]
    refine ⟨fun x hx g ↦ ?_⟩
    have hle : (⨆ q : T, MulAut.conj (Quotient.out q) • H) ≤
        (⨆ q : T, MulAut.conj (Quotient.out q) • H).comap (MulAut.conj g).toMonoidHom :=
      iSup_le fun q ↦ Subgroup.map_le_iff_le_comap.mp <| by
        change MulAut.conj g • (MulAut.conj (Quotient.out q) • H) ≤ _
        rw [← mul_smul, ← map_mul]
        let q' : T := QuotientGroup.mk (g * Quotient.out q)
        have heq_q' : MulAut.conj (g * Quotient.out q) • H = MulAut.conj (Quotient.out q') • H := by
          rw [← inf_eq_left.mpr (hconj_le_N _), ← Subgroup.subgroupOf_map_subtype,
            hfN_conj (g * Quotient.out q), Subgroup.subgroupOf_map_subtype,
            inf_eq_left.mpr (hconj_le_N _)]
        exact heq_q' ▸ le_iSup (fun r : T ↦ MulAut.conj (Quotient.out r) • H) q'
    exact hle hx
  by_contra hH_ne
  have hM_ne : M ≠ ⊥ := fun hM0 ↦ hH_ne (le_bot_iff.mp (hM0 ▸ hH_le_M))
  have hMN_nt : Nontrivial M_N :=
    (Subgroup.nontrivial_iff_ne_bot M_N).mpr fun h0 ↦ hM_ne (by simp [M, h0])
  have hZ_ne : Subgroup.center M_N ≠ ⊥ := _root_.Group.IsNilpotent.center_ne_bot M_N
  let eMN_M : M_N ≃* M := M_N.equivMapOfInjective N.subtype N.subtype_injective
  have hZ_M_ne : Subgroup.center M ≠ ⊥ := fun hZM0 ↦ hZ_ne <| eq_bot_iff.mpr fun x hx ↦ by
    have hex : eMN_M x ∈ Subgroup.center M := Subgroup.mem_center_iff.mpr fun y ↦ by
      simpa [map_mul] using congrArg eMN_M (Subgroup.mem_center_iff.mp hx (eMN_M.symm y))
    exact Subgroup.mem_bot.mpr (eMN_M.injective ((Subgroup.mem_bot.mp (hZM0 ▸ hex)).trans
      (map_one eMN_M).symm))
  let Z : Subgroup G := (Subgroup.center M).map M.subtype
  have : (Subgroup.center M).Characteristic := Subgroup.centerCharacteristic
  have hZ_norm : Z.Normal := ConjAct.normal_of_characteristic_of_normal
  have hZ_G_ne : Z ≠ ⊥ := fun hZ0 ↦ hZ_M_ne <| eq_bot_iff.mpr fun x hx ↦
    Subgroup.mem_bot.mpr <| M.subtype_injective <| Subgroup.mem_bot.mp (hZ0 ▸ ⟨x, hx, rfl⟩)
  have hZ_fi : Z.FiniteIndex := IsJustInfinite.finiteIndex_of_normal_of_ne_bot hZ_norm hZ_G_ne
  let eZ : Subgroup.center M ≃* Z :=
    (Subgroup.center M).equivMapOfInjective M.subtype M.subtype_injective
  have hZ_comm : IsMulCommutative Z := ⟨⟨fun a b ↦ eZ.symm.injective <| by
    rw [map_mul, map_mul]; exact mul_comm' (eZ.symm a) (eZ.symm b)⟩⟩
  exact hva ⟨Z, hZ_comm, hZ_fi⟩

/-- In a non-virtually-abelian just infinite group `G`, any commutative subgroup `H` whose
normalizer has finite index in `G` is trivial. -/
theorem IsJustInfinite.eq_bot_of_isMulCommutative_of_finiteIndex_normalizer {G : Type*} [Group G]
    [IsJustInfinite G] (hva : ¬ IsVirtuallyAbelian G) {H : Subgroup G}
    [(Subgroup.normalizer (H : Set G)).FiniteIndex] [IsMulCommutative H] : H = ⊥ := by
  let N : Subgroup G := (Subgroup.normalizer (H : Set G)).normalCore
  have hN_norm : N.Normal := inferInstance
  have hN_fi : N.FiniteIndex := inferInstance
  let A : Subgroup G := H ⊓ N
  have hAN_norm : (A.subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_right).mpr <|
      (le_inf (Subgroup.normalizer (H : Set G)).normalCore_le Subgroup.le_normalizer).trans
        Subgroup.inf_normalizer_le_normalizer_inf
  have hA_comm : IsMulCommutative A := ⟨⟨fun x y ↦ Subtype.ext <|
    show x.1 * y.1 = y.1 * x.1 from
      congrArg Subtype.val (mul_comm' (⟨x.1, x.2.1⟩ : H) (⟨y.1, y.2.1⟩ : H))⟩⟩
  have hA_bot : A = ⊥ :=
    IsJustInfinite.eq_bot_of_isMulCommutative_of_normal_finiteIndex hva hN_norm inf_le_right
      hAN_norm
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have hH_fin : Finite H := Finite.of_injective (fun x : H ↦ (QuotientGroup.mk x.1 : G ⧸ N))
    fun x y hxy ↦ Subtype.ext <| by
      have hmem : x.1⁻¹ * y.1 ∈ A :=
        ⟨H.mul_mem (H.inv_mem x.2) y.2, QuotientGroup.eq.mp hxy⟩
      rwa [hA_bot, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  exact IsJustInfinite.eq_bot_of_finite_of_finiteIndex_normalizer hH_fin

/-- **Existence of a basal subgroup (Wilson 1971)**: if `N` is a normal finite-index subgroup of
`G` and `H ≤ N` is a nontrivial subgroup normalized by `N`, then taking a `≤`-minimal nontrivial
finite intersection of `G`-conjugates of `H` yields a subgroup `B ≤ H` (`B ≠ ⊥`, `B ≤ N`,
`(B.subgroupOf N).Normal`, `(Subgroup.normalizer (B : Set G)).FiniteIndex`) whose `G`-conjugates
are pairwise either equal or trivially intersecting, and every `G`-conjugate of `B` is either
contained in `H` or intersects `H` trivially. -/
theorem exists_basal_subgroup {G : Type*} [Group G]
    {N H : Subgroup G} (hN_norm : N.Normal) [N.FiniteIndex]
    (hHN : H ≤ N) (hH_norm : (H.subgroupOf N).Normal) (hH_ne : H ≠ ⊥) :
    ∃ B : Subgroup G, B ≤ H ∧ B ≠ ⊥ ∧ B ≤ N ∧ (B.subgroupOf N).Normal ∧
      (Subgroup.normalizer (B : Set G)).FiniteIndex ∧
      B ≤ (Subgroup.normalizer (B : Set G)).normalCore ∧
      (∀ g : G, MulAut.conj g • B = B ∨ B ⊓ (MulAut.conj g • B) = ⊥) ∧
      (∀ g : G, MulAut.conj g • B ≤ H ∨ H ⊓ (MulAut.conj g • B) = ⊥) := by
  have hN_le_Hnorm : N ≤ Subgroup.normalizer (H : Set G) :=
    Subgroup.le_normalizer_of_normal_subgroupOf hHN
  let T := G ⧸ N
  have : Finite T := Subgroup.finite_quotient_of_finiteIndex
  have hconjH : ∀ g : G,
      MulAut.conj g • H = MulAut.conj (Quotient.out (QuotientGroup.mk g : T)) • H := fun g ↦ by
    let q : T := QuotientGroup.mk g
    have hrel : (Quotient.out q)⁻¹ * g ∈ N := QuotientGroup.eq.mp (Quotient.out_eq' q)
    have hfix : MulAut.conj ((Quotient.out q)⁻¹ * g) • H = H :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (hN_le_Hnorm hrel)
    conv_lhs => rw [show g = Quotient.out q * ((Quotient.out q)⁻¹ * g) by group,
      map_mul, mul_smul, hfix]
  have hN_le_conjH_norm : ∀ g : G,
      N ≤ Subgroup.normalizer (MulAut.conj g • H : Subgroup G) := fun g ↦ by
    rw [normalizer_conj_smul]
    have h := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g).mpr hN_le_Hnorm
    rwa [Subgroup.Normal.conj_smul_eq_self g N] at h
  let fam : Finset T → Subgroup G := fun J ↦ ⨅ q ∈ J, MulAut.conj (Quotient.out q) • H
  let q₁ : T := QuotientGroup.mk (1 : G)
  have hfam_q₁ : fam {q₁} = H := by
    simp only [fam, Finset.mem_singleton, iInf_iInf_eq_left]
    rw [← hconjH 1, map_one, one_smul]
  let S_sub : Set (Subgroup G) := { K : Subgroup G | ∃ J : Finset T, q₁ ∈ J ∧ K = fam J ∧ K ≠ ⊥ }
  have hS_fin : S_sub.Finite := (Set.finite_range fam).subset fun _ ⟨J, _, heq, _⟩ ↦ ⟨J, heq.symm⟩
  have hH_mem_S : H ∈ S_sub :=
    ⟨({q₁} : Finset T), Finset.mem_singleton_self q₁, hfam_q₁.symm, hH_ne⟩
  obtain ⟨B, ⟨J₀, hq₁_J₀, rfl, hB_ne⟩, hB_min⟩ := hS_fin.exists_minimal ⟨H, hH_mem_S⟩
  have hB_le_H : fam J₀ ≤ H :=
    (iInf₂_le (f := fun q (_ : q ∈ J₀) ↦ MulAut.conj (Quotient.out q) • H) q₁ hq₁_J₀).trans_eq
      (by rw [← hconjH 1, map_one, one_smul])
  have hB_le_N : fam J₀ ≤ N := hB_le_H.trans hHN
  have hN_le_Bnorm : N ≤ Subgroup.normalizer (fam J₀ : Set G) :=
    (le_iInf fun q ↦ (le_iInf fun _ ↦ hN_le_conjH_norm (Quotient.out q)).trans
      (Subgroup.iInf_normalizer_le_normalizer_iInf _)).trans
      (Subgroup.iInf_normalizer_le_normalizer_iInf _)
  have hB_norm_N : ((fam J₀).subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hB_le_N).mpr hN_le_Bnorm
  have hB_norm_fi : (Subgroup.normalizer (fam J₀ : Set G)).FiniteIndex :=
    Subgroup.finiteIndex_of_le hN_le_Bnorm
  have hB_dich_H : ∀ g : G, MulAut.conj g • fam J₀ ≤ H ∨ H ⊓ (MulAut.conj g • fam J₀) = ⊥ := by
    classical
    intro g
    by_cases hbot : fam J₀ ⊓ (MulAut.conj g⁻¹ • H) = ⊥
    · refine Or.inr ?_
      have hsmul := congrArg (fun K : Subgroup G ↦ MulAut.conj g • K) hbot
      rwa [Subgroup.smul_inf, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul,
        smul_bot, inf_comm] at hsmul
    · refine Or.inl ?_
      let J₁ : Finset T := insert (QuotientGroup.mk g⁻¹) J₀
      have hfam_J₁ : fam J₁ = (MulAut.conj g⁻¹ • H) ⊓ fam J₀ := by
        dsimp only [J₁, fam]; rw [Finset.iInf_insert, ← hconjH g⁻¹]
      have hB_le_J₁ : fam J₀ ≤ fam J₁ :=
        hB_min ⟨J₁, Finset.mem_insert_of_mem hq₁_J₀, rfl, by rwa [hfam_J₁, inf_comm]⟩
          (hfam_J₁.le.trans inf_le_right)
      have hsmul := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g).mpr
        (hB_le_J₁.trans (hfam_J₁.le.trans inf_le_left))
      rwa [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at hsmul
  have hconj_fam_eq : ∀ g : G, MulAut.conj g • fam J₀ =
      fam (by classical exact J₀.image fun q ↦ QuotientGroup.mk (g * Quotient.out q)) := by
    classical
    intro g
    change (fam J₀).map (MulAut.conj g).toMonoidHom = _
    dsimp only [fam]
    ext x
    rw [Subgroup.mem_map]
    simp only [Subgroup.mem_iInf, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨fun ⟨y, hy, hyx⟩ q hq ↦ ?_, fun hx ↦ ⟨g⁻¹ * x * g, fun q hq ↦ ?_, by
      change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩⟩
    · subst hyx
      have hmem := Subgroup.smul_mem_pointwise_smul y (MulAut.conj g) _ (hy q hq)
      rwa [← mul_smul, ← map_mul, hconjH (g * Quotient.out q)] at hmem
    · have hx_q := hx q hq
      rw [← hconjH (g * Quotient.out q), map_mul, mul_smul] at hx_q
      have hmem := Subgroup.smul_mem_pointwise_smul x (MulAut.conj g⁻¹) _ hx_q
      rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hmem
      simpa [MulAut.conj_apply] using hmem
  have hle_conj_of_inf_ne_bot : ∀ g : G, fam J₀ ⊓ (MulAut.conj g • fam J₀) ≠ ⊥ →
      fam J₀ ≤ MulAut.conj g • fam J₀ := fun g hne ↦ by
    classical
    let J₂ : Finset T := J₀ ∪ (J₀.image fun q ↦ QuotientGroup.mk (g * Quotient.out q))
    have hfam_J₂ : fam J₂ = fam J₀ ⊓ (MulAut.conj g • fam J₀) := by
      rw [hconj_fam_eq g]; dsimp only [J₂, fam]; rw [Finset.iInf_union]
    exact (hB_min ⟨J₂, Finset.mem_union_left _ hq₁_J₀, rfl, hfam_J₂ ▸ hne⟩
      (hfam_J₂.le.trans inf_le_left)).trans (hfam_J₂.le.trans inf_le_right)
  have hB_dich_B : ∀ g : G,
      MulAut.conj g • fam J₀ = fam J₀ ∨ fam J₀ ⊓ (MulAut.conj g • fam J₀) = ⊥ := fun g ↦ by
    by_cases hbot : fam J₀ ⊓ (MulAut.conj g • fam J₀) = ⊥
    · exact Or.inr hbot
    · refine Or.inl ?_
      have hB_le_conj := hle_conj_of_inf_ne_bot g hbot
      have hinv_le : MulAut.conj g⁻¹ • fam J₀ ≤ fam J₀ := by
        have h := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g⁻¹).mpr
          hB_le_conj
        rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at h
      have hinv_ne : fam J₀ ⊓ (MulAut.conj g⁻¹ • fam J₀) ≠ ⊥ := by
        rw [inf_eq_right.mpr hinv_le]
        intro h0
        have h := congrArg (fun K : Subgroup G ↦ MulAut.conj g • K) h0
        rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul, smul_bot] at h
        exact hB_ne h
      have hconj_le_B : MulAut.conj g • fam J₀ ≤ fam J₀ := by
        have h := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g).mpr
          (hle_conj_of_inf_ne_bot g⁻¹ hinv_ne)
        rwa [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at h
      exact le_antisymm hconj_le_B hB_le_conj
  have hB_le_core : fam J₀ ≤ (Subgroup.normalizer (fam J₀ : Set G)).normalCore := by
    rw [Subgroup.normalCore_eq_iInf_map_conj]
    refine le_iInf fun g ↦ ?_
    change fam J₀ ≤ MulAut.conj g • Subgroup.normalizer (fam J₀ : Set G)
    rw [← normalizer_conj_smul]
    rcases hB_dich_B g with heq | hdisj
    · rw [heq]; exact Subgroup.le_normalizer
    · have hBg_le_N : MulAut.conj g • fam J₀ ≤ N := by
        have h := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g).mpr hB_le_N
        rwa [Subgroup.Normal.conj_smul_eq_self g N] at h
      have hBg_norm_in_N : ((MulAut.conj g • fam J₀).subgroupOf N).Normal := by
        rw [Subgroup.normal_subgroupOf_iff_le_normalizer hBg_le_N, normalizer_conj_smul]
        have h := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g).mpr hN_le_Bnorm
        rwa [Subgroup.Normal.conj_smul_eq_self g N] at h
      exact (le_centralizer_of_normal_subgroupOf_of_inf_eq_bot hB_le_N hBg_le_N hB_norm_N
        hBg_norm_in_N hdisj).trans (Subgroup.centralizer_le_normalizer _)
  exact ⟨fam J₀, hB_le_H, hB_ne, hB_le_N, hB_norm_N, hB_norm_fi, hB_le_core, hB_dich_B, hB_dich_H⟩

/-- **Wilson's Complementation Lemma (disjointness)**: if `G` is a non-virtually-abelian just
infinite group, `N` is a normal finite-index subgroup of `G`, and `H ≤ N` is normalized by `N`,
then `H ⊓ (N ⊓ Subgroup.centralizer (H : Set G)) = ⊥`. -/
theorem IsJustInfinite.inf_centralizer_in_normal_eq_bot {G : Type*} [Group G]
    [IsJustInfinite G] (hva : ¬ IsVirtuallyAbelian G) {N H : Subgroup G}
    (hN_norm : N.Normal) [N.FiniteIndex] (hHN : H ≤ N)
    (hH_norm : (H.subgroupOf N).Normal) :
    H ⊓ (N ⊓ Subgroup.centralizer (H : Set G)) = ⊥ := by
  let Z_H : Subgroup G := H ⊓ (N ⊓ Subgroup.centralizer (H : Set G))
  have hZH_le_N : Z_H ≤ N := inf_le_left.trans hHN
  have hN_le_Hnorm : N ≤ Subgroup.normalizer (H : Set G) :=
    Subgroup.le_normalizer_of_normal_subgroupOf hHN
  have hN_le_ZHnorm : N ≤ Subgroup.normalizer (Z_H : Set G) :=
    (le_inf hN_le_Hnorm (le_inf Subgroup.le_normalizer
      (hN_le_Hnorm.trans (normalizer_le_normalizer_centralizer H)))).trans
      ((inf_le_inf_left _ Subgroup.inf_normalizer_le_normalizer_inf).trans
        Subgroup.inf_normalizer_le_normalizer_inf)
  have hZH_norm_N : (Z_H.subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hZH_le_N).mpr hN_le_ZHnorm
  have hZH_comm : IsMulCommutative Z_H := ⟨⟨fun a b ↦ Subtype.ext (b.2.2.2 a.1 a.2.1)⟩⟩
  exact IsJustInfinite.eq_bot_of_isMulCommutative_of_normal_finiteIndex hva hN_norm hZH_le_N
    hZH_norm_N

/-- **Wilson's Complementation Lemma (finite index of join)**: if `G` is a just infinite group,
`N` is a normal finite-index subgroup of `G`, and `H ≤ N` is normalized by `N`, then
`H ⊔ (N ⊓ Subgroup.centralizer (H : Set G))` has finite index in `G`. -/
theorem IsJustInfinite.finiteIndex_sup_centralizer_in_normal {G : Type*} [Group G]
    [IsJustInfinite G] {N H : Subgroup G}
    (hN_norm : N.Normal) [hN_fi : N.FiniteIndex] (hHN : H ≤ N)
    (hH_norm : (H.subgroupOf N).Normal) :
    (H ⊔ (N ⊓ Subgroup.centralizer (H : Set G))).FiniteIndex := by
  by_cases hH_bot : H = ⊥
  · subst hH_bot
    have hcent_bot : Subgroup.centralizer ((⊥ : Subgroup G) : Set G) = ⊤ := by
      ext x; simp [Subgroup.mem_centralizer_iff]
    rw [hcent_bot, inf_top_eq, bot_sup_eq]
    exact hN_fi
  · obtain ⟨B, _, hB_ne, hBN, _, _, -, _, hB_dichH⟩ :=
      exists_basal_subgroup hN_norm hHN hH_norm hH_bot
    let M : Subgroup G := ⨆ g : G, MulAut.conj g • B
    have hM_norm : M.Normal := ⟨fun x hx k ↦
      (iSup_le (a := M.comap (MulAut.conj k).toMonoidHom) fun g ↦
        Subgroup.map_le_iff_le_comap.mp <| by
          change MulAut.conj k • (MulAut.conj g • B) ≤ M
          rw [← mul_smul, ← map_mul]
          exact le_iSup (fun u : G ↦ MulAut.conj u • B) (k * g)) hx⟩
    have hB_le_M : B ≤ M := by simpa using le_iSup (fun g : G ↦ MulAut.conj g • B) 1
    have hM_fi : M.FiniteIndex := IsJustInfinite.finiteIndex_of_normal_of_ne_bot hM_norm
      fun hM0 ↦ hB_ne (le_bot_iff.mp (hM0 ▸ hB_le_M))
    refine @Subgroup.finiteIndex_of_le G _ M _ hM_fi (iSup_le fun g ↦ ?_)
    rcases hB_dichH g with hleH | hdisjH
    · exact hleH.trans le_sup_left
    · have hBg_le_N : MulAut.conj g • B ≤ N := by
        have h := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g).mpr hBN
        rwa [Subgroup.Normal.conj_smul_eq_self g N] at h
      have hBg_norm_N : ((MulAut.conj g • B).subgroupOf N).Normal := by
        rw [Subgroup.normal_subgroupOf_iff_le_normalizer hBg_le_N, normalizer_conj_smul]
        have h := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g).mpr
          (Subgroup.le_normalizer_of_normal_subgroupOf hBN)
        rwa [Subgroup.Normal.conj_smul_eq_self g N] at h
      exact (le_inf hBg_le_N (le_centralizer_of_normal_subgroupOf_of_inf_eq_bot hBg_le_N hHN
        hBg_norm_N hH_norm (inf_comm H _ ▸ hdisjH))).trans le_sup_right

/-- **Dedekind's modular law for normalized subgroups**: if `A ≤ C` and `C` normalizes `B`
(`C ≤ Subgroup.normalizer (B : Set G)`), then `(A ⊔ B) ⊓ C = A ⊔ (B ⊓ C)`. -/
theorem sup_inf_assoc_of_le_of_le_normalizer {G : Type*} [Group G] {A B C : Subgroup G}
    (hAC : A ≤ C) (hCB : C ≤ Subgroup.normalizer (B : Set G)) :
    (A ⊔ B) ⊓ C = A ⊔ (B ⊓ C) := by
  have hAC_norm : A ≤ Subgroup.normalizer (B : Set G) := hAC.trans hCB
  have hAC_norm' : A ≤ Subgroup.normalizer ((B ⊓ C : Subgroup G) : Set G) :=
    (le_inf hAC_norm (hAC.trans Subgroup.le_normalizer)).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  apply SetLike.ext'
  rw [Subgroup.coe_inf, Subgroup.coe_mul_of_left_le_normalizer_right A B hAC_norm,
    Subgroup.coe_mul_of_left_le_normalizer_right A (B ⊓ C) hAC_norm',
    Subgroup.mul_inf_assoc A B C hAC]

/-- **Finite-index stability of centralizers in just infinite groups**: if `G` is a
non-virtually-abelian just infinite group, `N` is a normal finite-index subgroup of `G`,
`K ≤ H ≤ N` with `(K.subgroupOf N).Normal` and `(H.subgroupOf N).Normal`, and `K` has finite
relative index in `H`, then `N ⊓ Subgroup.centralizer (K : Set G)` equals
`N ⊓ Subgroup.centralizer (H : Set G)`. -/
theorem IsJustInfinite.eq_inf_centralizer_of_isFiniteRelIndex {G : Type*} [Group G]
    [IsJustInfinite G] (hva : ¬ IsVirtuallyAbelian G) {N H K : Subgroup G}
    (hN_norm : N.Normal) [N.FiniteIndex] (hKH : K ≤ H) (hHN : H ≤ N)
    (hK_norm : (K.subgroupOf N).Normal) (hH_norm : (H.subgroupOf N).Normal)
    [K.IsFiniteRelIndex H] :
    N ⊓ Subgroup.centralizer (K : Set G) = N ⊓ Subgroup.centralizer (H : Set G) := by
  let C_K : Subgroup G := N ⊓ Subgroup.centralizer (K : Set G)
  refine le_antisymm ?_ (inf_le_inf_left N (Subgroup.centralizer_le hKH))
  have hK_inf_CK : K ⊓ C_K = ⊥ :=
    IsJustInfinite.inf_centralizer_in_normal_eq_bot hva hN_norm (hKH.trans hHN) hK_norm
  let L : Subgroup G := H ⊓ C_K
  have hKL_bot : K ⊓ L = ⊥ := by
    rw [show K ⊓ (H ⊓ C_K) = (K ⊓ H) ⊓ C_K from (inf_assoc K H C_K).symm, inf_eq_left.mpr hKH]
    exact hK_inf_CK
  have : (K.subgroupOf H).FiniteIndex := inferInstance
  have : Finite (H ⧸ K.subgroupOf H) := Subgroup.finite_quotient_of_finiteIndex
  have hL_fin : Finite L := Finite.of_injective
    (fun x : L ↦ (QuotientGroup.mk ⟨x.1, x.2.1⟩ : H ⧸ K.subgroupOf H))
    fun x y hxy ↦ Subtype.ext <| by
      have hrel : (⟨x.1, x.2.1⟩ : H)⁻¹ * ⟨y.1, y.2.1⟩ ∈ K.subgroupOf H :=
        QuotientGroup.eq.mp hxy
      have hmem : x.1⁻¹ * y.1 ∈ K ⊓ L := ⟨hrel, L.mul_mem (L.inv_mem x.2) y.2⟩
      rwa [hKL_bot, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  have hN_CK : N ≤ Subgroup.normalizer (C_K : Set G) :=
    (le_inf Subgroup.le_normalizer
      ((Subgroup.le_normalizer_of_normal_subgroupOf (hKH.trans hHN)).trans
        (normalizer_le_normalizer_centralizer K))).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  have hL_le_N : L ≤ N := inf_le_left.trans hHN
  have hL_norm_N : (L.subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hL_le_N).mpr <|
      (le_inf (Subgroup.le_normalizer_of_normal_subgroupOf hHN) hN_CK).trans
        Subgroup.inf_normalizer_le_normalizer_inf
  have hL_bot : L = ⊥ :=
    IsJustInfinite.eq_bot_of_finite_of_normal_finiteIndex hL_le_N hL_norm_N hL_fin
  have hCK_norm_N : (C_K.subgroupOf N).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).mpr hN_CK
  exact le_inf inf_le_left (le_centralizer_of_normal_subgroupOf_of_inf_eq_bot inf_le_left hHN
    hCK_norm_N hH_norm (inf_comm H C_K ▸ hL_bot))

/-- Commensurability formulation of finite-index centralizer stability: if `K ≤ H ≤ N` has finite
relative index in `H` and both `K` and `H` are normalized by `N`, then `N ⊓ centralizer K` and
`N ⊓ centralizer H` are commensurable. -/
theorem IsJustInfinite.commensurable_inf_centralizer_of_isFiniteRelIndex {G : Type*} [Group G]
    [IsJustInfinite G] (hva : ¬ IsVirtuallyAbelian G) {N H K : Subgroup G}
    (hN_norm : N.Normal) [N.FiniteIndex] (hKH : K ≤ H) (hHN : H ≤ N)
    (hK_norm : (K.subgroupOf N).Normal) (hH_norm : (H.subgroupOf N).Normal)
    [K.IsFiniteRelIndex H] :
    (N ⊓ Subgroup.centralizer (K : Set G)).Commensurable
      (N ⊓ Subgroup.centralizer (H : Set G)) := by
  rw [IsJustInfinite.eq_inf_centralizer_of_isFiniteRelIndex hva hN_norm hKH hHN hK_norm hH_norm]

end WilsonBasalAndComplementation

end PaperLib.Group
