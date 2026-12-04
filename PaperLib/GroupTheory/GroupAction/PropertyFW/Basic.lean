module

public import PaperLib.GroupTheory.GroupAction.Commensurating
public import Mathlib.GroupTheory.Index
public import TauCeti.GroupTheory.GTree.Basic

import TauCeti.GroupTheory.GTree.Line

/-!
# Property (FW), Property (PW), and Finite-Index Stability

Building on `PaperLib.GroupTheory.GroupAction.Commensurating`, this module defines Cornulier's
Property (FW), relative Property (FW), Property (PW), and Serre's Property (FA), and proves
small-model universe lifting, uniform boundedness, permanence under finite groups, homomorphisms,
and isomorphisms, countability of Property (PW), homomorphism obstructions into Property (PW) and
into `ℤ`, and finite-index subgroup invariance of Property (FW).

## Main declarations

* `Subgroup.HasRelPropertyFW`, `Group.HasPropertyFW`: relative and absolute Property (FW), defined
  in the small-model universe of `G` and lifted across all universes via
  `Subgroup.HasRelPropertyFW.isTransfixed` and `Group.HasPropertyFW.isTransfixed`.
* `Group.HasPropertyPW`, `Group.HasPropertyPW.of_properCommensurated`,
  `Group.hasPropertyPW_iff_exists_univ`: Property (PW) and its universe independence.
* `Group.HasPropertyFA`, `Group.hasPropertyFA_iff_isEllipticSubgroup_top`: Serre's Property (FA) on
  `G`-trees (`TauCeti.GTree`) and its equivalence with ellipticity of `⊤ : Subgroup G`.
* `Group.HasPropertyPW.countable`, `not_countable_pi_multiplicative_zmod_two`,
  `Group.not_hasPropertyPW_pi_multiplicative_zmod_two`: countability of groups with Property (PW)
  and failure of Property (PW) for `ℕ → Multiplicative (ZMod 2)` via Cantor diagonalization.
* `Group.HasPropertyFW.finite_range_of_hasPropertyPW`,
  `Group.finite_of_hasPropertyFW_of_hasPropertyPW`: homomorphism obstructions from Property (FW)
  into Property (PW).
* `Group.hasPropertyPW_multiplicative_int`, `Group.not_hasPropertyFW_multiplicative_int`,
  `Group.not_hasPropertyFA_multiplicative_int`,
  `Group.HasPropertyFW.monoidHom_multiplicative_int_eq_one`,
  `Group.HasPropertyFW.addMonoidHom_int_eq_zero`: `ℤ` consequences for Properties (PW), (FW), and
  (FA), and triviality of homomorphisms into `ℤ` from groups with Property (FW).
* `Group.hasPropertyFW_iff_of_index_ne_zero`, `Group.hasPropertyFW_iff_of_finiteIndex`:
  finite-index subgroup invariance of Property (FW) via coset transversals and the coinduced
  `G`-set `(G ⧸ H) × S`.
-/

@[expose] public section

open scoped symmDiff Pointwise

universe u v w

/-! ### Property (FW), relative Property (FW), Property (PW), and Serre's Property (FA) -/

/-- A subgroup `H ≤ G` (`G : Type u`) has *relative Property (FW)* if for every left `G`-set
`S : Type u` and every subset `A : Set S` commensurated by `G`, the subgroup `H` transfixes `A`. -/
def Subgroup.HasRelPropertyFW {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  ∀ (S : Type u) [MulAction G S] (A : Set S),
    MulAction.IsCommensurated G A → MulAction.IsTransfixed H A

/-- `H.HasRelPropertyFW` holds iff every `G`-commensurated subset on a `Type u` carrier is
`H`-transfixed. -/
@[grind =]
theorem Subgroup.hasRelPropertyFW_iff {G : Type u} [Group G] {H : Subgroup G} :
    H.HasRelPropertyFW ↔
      ∀ (S : Type u) [MulAction G S] (A : Set S),
        MulAction.IsCommensurated G A → MulAction.IsTransfixed H A := Iff.rfl

/-- A group `G` has *Property (FW)* if `(⊤ : Subgroup G)` has relative Property (FW), i.e. `G`
transfixes every subset commensurated by `G`. -/
def Group.HasPropertyFW (G : Type u) [Group G] : Prop :=
  (⊤ : Subgroup G).HasRelPropertyFW

/-- Equivalence between `Group.HasPropertyFW G` and `(⊤ : Subgroup G).HasRelPropertyFW`. -/
theorem Group.hasPropertyFW_def (G : Type u) [Group G] :
    Group.HasPropertyFW G ↔ (⊤ : Subgroup G).HasRelPropertyFW := Iff.rfl

/-- Equivalence between `Group.HasPropertyFW G` and direct transfixing by `G` on all `G`-sets in
`Type u`. -/
@[grind =]
theorem Group.hasPropertyFW_iff {G : Type u} [Group G] :
    Group.HasPropertyFW G ↔
      ∀ (S : Type u) [MulAction G S] (A : Set S),
        MulAction.IsCommensurated G A → MulAction.IsTransfixed G A := by
  refine ⟨fun h S _ A hA ↦ ?_, fun h S _ A hA ↦ (h S A hA).subgroup ⊤⟩
  obtain ⟨B, hinv, hfin⟩ := h S A hA
  exact ⟨B, fun g b hb ↦ hinv ⟨g, Subgroup.mem_top g⟩ b hb, hfin⟩

/-- A group `K` (`K : Type u`) has *Property (PW)* if `K` admits a left `K`-set `S : Type u` with
a proper commensurated subset `C : Set S`. -/
def Group.HasPropertyPW (K : Type u) [Group K] : Prop :=
  ∃ (S : Type u) (_ : MulAction K S) (C : Set S), MulAction.IsProperCommensurated K C

/-- `Group.HasPropertyPW K` holds iff `K` admits a proper commensurated subset on some
`Type u` carrier. -/
@[grind =]
theorem Group.hasPropertyPW_iff {K : Type u} [Group K] :
    Group.HasPropertyPW K ↔
      ∃ (S : Type u) (_ : MulAction K S) (C : Set S),
        MulAction.IsProperCommensurated K C := Iff.rfl

/-- A group `G` has *Serre's Property (FA)* (for trees with vertex universe `u` and dart universe
`v`) if every `G`-tree `T : TauCeti.GTree.{u, v} G` admits a global fixed vertex `x : T.V`. -/
def Group.HasPropertyFA (G : Type w) [Group G] : Prop :=
  ∀ T : TauCeti.GTree.{u, v} G, ∃ x : T.V, ∀ g : G, g • x = x

/-- `Group.HasPropertyFA G` holds iff every `G`-tree has a `G`-fixed vertex. -/
@[grind =]
theorem Group.hasPropertyFA_iff {G : Type w} [Group G] :
    Group.HasPropertyFA.{u, v} G ↔
      ∀ T : TauCeti.GTree.{u, v} G, ∃ x : T.V, ∀ g : G, g • x = x := Iff.rfl

/-- Bridge to `TauCeti.GTree.IsEllipticSubgroup`: `G` has Serre's Property (FA) if and only if
`(⊤ : Subgroup G)` is elliptic in every `G`-tree `T : TauCeti.GTree.{u, v} G`. -/
theorem Group.hasPropertyFA_iff_isEllipticSubgroup_top {G : Type w} [Group G] :
    Group.HasPropertyFA.{u, v} G ↔ ∀ T : TauCeti.GTree.{u, v} G, T.IsEllipticSubgroup ⊤ := by
  refine forall_congr' fun T ↦ ?_
  rw [TauCeti.GTree.isEllipticSubgroup_iff_forall]
  exact exists_congr fun _ ↦ ⟨fun h g _ ↦ h g, fun h g ↦ h g (Subgroup.mem_top g)⟩

/-! ### Small-model universe lifting, uniform boundedness, finite groups, and isomorphisms -/

section Permanence

/-- Universe-polymorphic elimination for `Subgroup.HasRelPropertyFW`: checking relative
Property (FW) on sets in `Type u` implies transfixing of commensurated subsets in any universe
`Type v`. -/
theorem Subgroup.HasRelPropertyFW.isTransfixed {G : Type u} [Group G] {H : Subgroup G}
    (hH : H.HasRelPropertyFW) {S : Type v} [MulAction G S] {A : Set S}
    (hA : MulAction.IsCommensurated G A) : MulAction.IsTransfixed H A := by
  obtain ⟨Q, actQ, e, he⟩ := MulAction.exists_small_equiv_commensuratedMovedUnion hA
  let _ : MulAction G Q := actQ
  obtain ⟨B_Q, hBQ_inv, hBQ_fin⟩ :=
    MulAction.isTransfixed_iff.mp (hH Q _ (hA.movedUnion_preimage e he))
  let B : Set S := (A \ MulAction.commensuratedMovedUnion G A) ∪ Subtype.val '' (e '' B_Q)
  have hB_inv : ∀ h : H, ∀ b ∈ B, h • b ∈ B := by
    rintro h b (hb | ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
    · exact Or.inl (MulAction.smul_mem_sdiff_commensuratedMovedUnion h.1 hb)
    · exact Or.inr ⟨_, ⟨h • q, hBQ_inv h q hq, rfl⟩, by change (e (h.1 • q)).1 = _; rw [he]; rfl⟩
  refine MulAction.isTransfixed_iff.mpr ⟨B, hB_inv, ?_⟩
  rw [MulAction.symmDiff_sdiff_commensuratedMovedUnion_union_image e B_Q]
  exact (hBQ_fin.image e).image Subtype.val

/-- Universe-polymorphic elimination for `Group.HasPropertyFW`: if `G : Type u` has Property (FW),
then `G` transfixes every commensurated subset `A : Set S` in any universe `Type v`. -/
theorem Group.HasPropertyFW.isTransfixed {G : Type u} [Group G] (hG : Group.HasPropertyFW G)
    {S : Type v} [MulAction G S] {A : Set S} (hA : MulAction.IsCommensurated G A) :
    MulAction.IsTransfixed G A := by
  obtain ⟨B, hinv, hfin⟩ :=
    MulAction.isTransfixed_iff.mp (Subgroup.HasRelPropertyFW.isTransfixed hG hA)
  exact MulAction.isTransfixed_iff.mpr ⟨B, fun g b hb ↦ hinv ⟨g, Subgroup.mem_top g⟩ b hb, hfin⟩

/-- If `G` has Property (FW) and commensurates `A : Set S` (in any universe `Type v`), then the
commensurating length function `commensuratingLength A` is uniformly bounded on `G`. -/
theorem Group.HasPropertyFW.exists_commensuratingLength_le {G : Type u} [Group G]
    (hG : Group.HasPropertyFW G) {S : Type v} [MulAction G S] {A : Set S}
    (hA : MulAction.IsCommensurated G A) :
    ∃ M : ℕ, ∀ g : G, MulAction.commensuratingLength A g ≤ M :=
  (hG.isTransfixed hA).exists_commensuratingLength_le

/-- Universe-independence of `Group.HasPropertyPW`: admitting a proper commensurated subset in
any universe `Type v` implies `Group.HasPropertyPW K` (in the universe `Type u` of `K`). -/
theorem Group.HasPropertyPW.of_properCommensurated {K : Type u} [Group K] {S : Type v}
    [MulAction K S] {C : Set S} (hC : MulAction.IsProperCommensurated K C) :
    Group.HasPropertyPW K := by
  obtain ⟨hC_comm, hC_lev⟩ := MulAction.isProperCommensurated_iff.mp hC
  obtain ⟨Q, actQ, e, he⟩ := MulAction.exists_small_equiv_commensuratedMovedUnion hC_comm
  let _ : MulAction K Q := actQ
  refine ⟨Q, actQ, {q : Q | (e q).1 ∈ C}, MulAction.isProperCommensurated_iff.mpr
    ⟨hC_comm.movedUnion_preimage e he, fun n ↦ ?_⟩⟩
  simp_rw [MulAction.commensuratingLength_movedUnion_preimage e he]
  exact hC_lev n

/-- Universe-polymorphic characterization of `Group.HasPropertyPW`: `K` has Property (PW) if and
only if it admits a proper commensurated subset in `Type (max u v)`. -/
theorem Group.hasPropertyPW_iff_exists_univ {K : Type u} [Group K] :
    Group.HasPropertyPW K ↔
      ∃ (S : Type (max u v)) (_ : MulAction K S) (C : Set S),
        MulAction.IsProperCommensurated K C :=
  ⟨fun ⟨S, actS, C, hC⟩ ↦ by
    let _ : MulAction K S := actS
    exact ⟨ULift.{v} S, MulAction.uliftMulAction K S, ULift.up '' C, hC.ulift_image⟩,
   fun ⟨_, _, _, hC⟩ ↦ .of_properCommensurated hC⟩

/-- Relative Property (FW) passes to smaller subgroups `K ≤ H`. -/
theorem Subgroup.HasRelPropertyFW.of_le {G : Type u} [Group G] {H K : Subgroup G}
    (hH : H.HasRelPropertyFW) (hKH : K ≤ H) : K.HasRelPropertyFW :=
  fun S _ A hA ↦ (hH S A hA).of_le hKH

/-- Relative Property (FW) pushes forward along group homomorphisms `φ : G →* G'`. -/
theorem Subgroup.HasRelPropertyFW.mapHom {G : Type u} {G' : Type v} [Group G] [Group G']
    {H : Subgroup G} (hH : H.HasRelPropertyFW) (φ : G →* G') :
    (H.map φ).HasRelPropertyFW := by
  intro S _ A hA
  let _ : MulAction G S := MulAction.compHom S φ
  obtain ⟨B, hinv, hfin⟩ := MulAction.isTransfixed_iff.mp (hH.isTransfixed (hA.compHom φ))
  exact MulAction.isTransfixed_iff.mpr ⟨B, fun ⟨_, h, hh, rfl⟩ b hb ↦ hinv ⟨h, hh⟩ b hb, hfin⟩

/-- Property (FW) passes to surjective homomorphic images (quotients). -/
theorem Group.HasPropertyFW.of_surjective {G : Type u} {G' : Type v} [Group G] [Group G']
    (hG : Group.HasPropertyFW G) (φ : G →* G') (hφ : Function.Surjective φ) :
    Group.HasPropertyFW G' := by
  rw [Group.hasPropertyFW_def]
  exact Subgroup.map_top_of_surjective φ hφ ▸ Subgroup.HasRelPropertyFW.mapHom hG φ

/-- Every finite subgroup has relative Property (FW) in any ambient group. -/
theorem Subgroup.hasRelPropertyFW_of_finite {G : Type u} [Group G] (H : Subgroup G) [Finite H] :
    H.HasRelPropertyFW := by
  intro S _ A hA
  let B : Set S := ⋃ h : H, (h : G) • A
  have hinv : ∀ h : H, ∀ b ∈ B, h • b ∈ B := fun h b hb ↦ by
    obtain ⟨h', hh'⟩ := Set.mem_iUnion.mp hb
    refine Set.mem_iUnion.mpr ⟨h * h', ?_⟩
    rw [Subgroup.coe_mul, mul_smul]
    exact Set.smul_mem_smul_set hh'
  have hsub : A ∆ B ⊆ ⋃ h : H, (((h : G) • A) ∆ A) := fun x hx ↦ by
    rcases hx with ⟨hxA, hxnotB⟩ | ⟨hxB, hxnotA⟩
    · exact absurd (Set.mem_iUnion.mpr ⟨1, by simpa using hxA⟩) hxnotB
    · obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hxB
      exact Set.mem_iUnion.mpr ⟨h, Or.inl ⟨hh, hxnotA⟩⟩
  exact MulAction.isTransfixed_iff.mpr
    ⟨B, hinv, (Set.finite_iUnion fun h : H ↦ MulAction.isCommensurated_iff.mp hA h.1).subset hsub⟩

/-- The trivial subgroup `⊥ ≤ G` satisfies relative Property (FW). -/
@[simp]
theorem Subgroup.hasRelPropertyFW_bot {G : Type u} [Group G] :
    (⊥ : Subgroup G).HasRelPropertyFW :=
  Subgroup.hasRelPropertyFW_of_finite ⊥

/-- Every finite group satisfies Property (FW). -/
theorem Group.hasPropertyFW_of_finite (G : Type u) [Group G] [Finite G] :
    Group.HasPropertyFW G :=
  Subgroup.hasRelPropertyFW_of_finite (⊤ : Subgroup G)

/-- Property (FW) is invariant under group isomorphisms `G ≃* G'`. -/
theorem MulEquiv.hasPropertyFW_iff {G : Type u} {G' : Type v} [Group G] [Group G']
    (e : G ≃* G') : Group.HasPropertyFW G ↔ Group.HasPropertyFW G' :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- Property (PW) pulls back along group homomorphisms with finite kernel; in particular along
injective group homomorphisms. -/
theorem Group.HasPropertyPW.of_ker_finite {K : Type u} {K' : Type v} [Group K] [Group K']
    (hK' : Group.HasPropertyPW K') (φ : K →* K') (hker : (φ.ker : Set K).Finite) :
    Group.HasPropertyPW K := by
  obtain ⟨S, actS, C, hC⟩ := hK'
  obtain ⟨hcomm, hlev⟩ := MulAction.isProperCommensurated_iff.mp hC
  let _ : MulAction K S := MulAction.compHom S φ
  refine .of_properCommensurated (S := S) (C := C)
    (MulAction.isProperCommensurated_iff.mpr ⟨hcomm.compHom φ, fun n ↦ ?_⟩)
  have hpre : {k : K | MulAction.commensuratingLength C k = n} =
      φ ⁻¹' {k' : K' | MulAction.commensuratingLength C k' = n} := by
    ext k
    simp [MulAction.commensuratingLength_compHom]
  rw [hpre]
  have hfib : ∀ k' : K', (φ ⁻¹' ({k'} : Set K')).Finite := fun k' ↦ by
    by_cases hex : ∃ k₀ : K, φ k₀ = k'
    · obtain ⟨k₀, rfl⟩ := hex
      refine (hker.image (k₀ * ·)).subset fun k hk ↦ ⟨k₀⁻¹ * k, ?_, by simp⟩
      change φ (k₀⁻¹ * k) = 1
      rw [map_mul, map_inv, inv_mul_eq_one]; exact (Set.mem_singleton_iff.mp hk).symm
    · convert Set.finite_empty; ext k; exact ⟨fun hk ↦ hex ⟨k, hk⟩, False.elim⟩
  exact ((hlev n).biUnion fun k' _ ↦ hfib k').subset
    fun k hk ↦ Set.mem_biUnion (x := φ k) hk (Set.mem_singleton (φ k))

/-- Property (PW) passes along injective group homomorphisms. -/
theorem Group.HasPropertyPW.of_injective {K : Type u} {K' : Type v} [Group K] [Group K']
    (hK' : Group.HasPropertyPW K') (φ : K →* K') (hφ : Function.Injective φ) :
    Group.HasPropertyPW K :=
  hK'.of_ker_finite φ (by rw [(MonoidHom.ker_eq_bot_iff φ).mpr hφ]; exact Set.finite_singleton 1)

/-- Property (PW) is invariant under group isomorphisms `K ≃* K'`. -/
theorem MulEquiv.hasPropertyPW_iff {K : Type u} {K' : Type v} [Group K] [Group K']
    (e : K ≃* K') : Group.HasPropertyPW K ↔ Group.HasPropertyPW K' :=
  ⟨fun h ↦ h.of_injective e.symm.toMonoidHom e.symm.injective,
    fun h ↦ h.of_injective e.toMonoidHom e.injective⟩

/-- Serre's Property (FA) passes to surjective homomorphic images (quotients). -/
theorem Group.HasPropertyFA.of_surjective {G : Type w} {G' : Type*} [Group G] [Group G']
    (hG : Group.HasPropertyFA.{u, v} G) (φ : G →* G') (hφ : Function.Surjective φ) :
    Group.HasPropertyFA.{u, v} G' := by
  intro T
  obtain ⟨x, hx⟩ := hG
    { toSerreGraph := T.toSerreGraph
      isTree := T.isTree
      action := T.action.comp φ
      action_smul_ne_rev := fun g e ↦ T.action_smul_ne_rev (φ g) e }
  exact ⟨x, fun g' ↦ let ⟨g, hg⟩ := hφ g'; hg ▸ hx g⟩

/-- Serre's Property (FA) is invariant under group isomorphisms `G ≃* G'`. -/
theorem MulEquiv.hasPropertyFA_iff {G : Type*} {G' : Type*} [Group G] [Group G']
    (e : G ≃* G') : Group.HasPropertyFA.{u, v} G ↔ Group.HasPropertyFA.{u, v} G' :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

end Permanence

/-! ### Countability of Property (PW), homomorphism obstructions, and `ℤ` consequences -/

section ObstructionsAndInt

/-- Every group `K` with Property (PW) is countable. -/
theorem Group.HasPropertyPW.countable {K : Type u} [Group K] (hK : Group.HasPropertyPW K) :
    Countable K := by
  obtain ⟨S, actS, C, hC⟩ := hK
  obtain ⟨_, hlev⟩ := MulAction.isProperCommensurated_iff.mp hC
  let _ : MulAction K S := actS
  rw [← Set.countable_univ_iff, show (Set.univ : Set K) =
    ⋃ n : ℕ, {k : K | MulAction.commensuratingLength C k = n} by ext; simp]
  exact Set.countable_iUnion fun n ↦ (hlev n).countable

/-- Uncountability of the infinite elementary abelian `2`-product `ℕ → Multiplicative (ZMod 2)`
by Cantor's diagonal argument. -/
theorem not_countable_pi_multiplicative_zmod_two :
    ¬ Countable (ℕ → Multiplicative (ZMod 2)) := by
  intro _
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Multiplicative (ZMod 2))
  let diag : ℕ → Multiplicative (ZMod 2) := fun n ↦
    if f n n = Multiplicative.ofAdd 0 then Multiplicative.ofAdd 1 else Multiplicative.ofAdd 0
  obtain ⟨n, hn⟩ := hf diag
  have hdiag : f n n = diag n := congrFun hn n
  dsimp only [diag] at hdiag
  split_ifs at hdiag with h0
  · rw [h0] at hdiag; exact absurd hdiag (by decide)
  · exact h0 hdiag

/-- The uncountable product group `∏_{n ∈ ℕ} ℤ/2ℤ` (`ℕ → Multiplicative (ZMod 2)`) fails
Property (PW). -/
theorem Group.not_hasPropertyPW_pi_multiplicative_zmod_two :
    ¬ Group.HasPropertyPW (ℕ → Multiplicative (ZMod 2)) :=
  fun h ↦ not_countable_pi_multiplicative_zmod_two h.countable

/-- Homomorphism obstruction: for any group `G` with Property (FW), any group `K` with
Property (PW), and any homomorphism `φ : G →* K`, the image `(φ.range : Set K)` is finite. -/
theorem Group.HasPropertyFW.finite_range_of_hasPropertyPW {G : Type u} {K : Type v}
    [Group G] [Group K] (hG : Group.HasPropertyFW G) (hK : Group.HasPropertyPW K)
    (φ : G →* K) : (φ.range : Set K).Finite := by
  obtain ⟨S, actS, C, hC⟩ := hK
  obtain ⟨hcomm, hlev⟩ := MulAction.isProperCommensurated_iff.mp hC
  let _ : MulAction K S := actS
  let _ : MulAction G S := MulAction.compHom S φ
  obtain ⟨M, hM⟩ := hG.exists_commensuratingLength_le (hcomm.compHom φ)
  refine ((Finset.finite_toSet (Finset.range (M + 1))).biUnion fun n _ ↦ hlev n).subset ?_
  rintro _ ⟨g, rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨MulAction.commensuratingLength C (φ g), ?_, rfl⟩
  refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
  simpa only [MulAction.commensuratingLength_compHom] using hM g

/-- Subtype `Finite` form of `Group.HasPropertyFW.finite_range_of_hasPropertyPW`. -/
theorem Group.HasPropertyFW.finite_range_subtype_of_hasPropertyPW {G : Type u} {K : Type v}
    [Group G] [Group K] (hG : Group.HasPropertyFW G) (hK : Group.HasPropertyPW K)
    (φ : G →* K) : Finite φ.range :=
  (hG.finite_range_of_hasPropertyPW hK φ).to_subtype

/-- A group that simultaneously satisfies Property (FW) and Property (PW) must be finite. -/
theorem Group.finite_of_hasPropertyFW_of_hasPropertyPW {G : Type u} [Group G]
    (hFW : Group.HasPropertyFW G) (hPW : Group.HasPropertyPW G) : Finite G := by
  have hfin := hFW.finite_range_of_hasPropertyPW hPW (MonoidHom.id G)
  have huniv : ((MonoidHom.id G).range : Set G) = Set.univ :=
    Set.eq_univ_of_forall fun g ↦ ⟨g, rfl⟩
  rw [huniv] at hfin
  exact Set.finite_univ_iff.mp hfin

/-- The infinite cyclic group `Multiplicative ℤ` satisfies Property (PW). -/
theorem Group.hasPropertyPW_multiplicative_int : Group.HasPropertyPW (Multiplicative ℤ) :=
  ⟨ℤ, inferInstance, MulAction.intHalfLine, MulAction.isProperCommensurated_intHalfLine⟩

/-- The infinite cyclic group `Multiplicative ℤ` fails Property (FW). -/
theorem Group.not_hasPropertyFW_multiplicative_int :
    ¬ Group.HasPropertyFW (Multiplicative ℤ) :=
  fun hFW ↦ MulAction.not_isTransfixed_intHalfLine
    (hFW.isTransfixed MulAction.isCommensurated_intHalfLine)

private def uliftSerreGraph (Γ : TauCeti.SerreGraph.{0, 0}) : TauCeti.SerreGraph.{u, v} where
  V := ULift.{u} Γ.V
  E := ULift.{v} Γ.E
  src e := ULift.up (Γ.src e.down)
  rev e := ULift.up (Γ.rev e.down)
  rev_rev e := congrArg ULift.up (Γ.rev_rev e.down)
  rev_ne e h := Γ.rev_ne e.down (ULift.up.inj h)

private def uliftGTree {G : Type w} [Group G] (T : TauCeti.GTree.{0, 0} G) :
    TauCeti.GTree.{u, v} G where
  toSerreGraph := uliftSerreGraph.{u, v} T.toSerreGraph
  isTree := by
    let Γ' := uliftSerreGraph.{u, v} T.toSerreGraph
    let toOrig : Γ'.Hom T.toSerreGraph :=
      { mapV := ULift.down, mapE := ULift.down, map_src := fun _ ↦ rfl, map_rev := fun _ ↦ rfl }
    let fromOrig : T.toSerreGraph.Hom Γ' :=
      { mapV := ULift.up, mapE := ULift.up, map_src := fun _ ↦ rfl, map_rev := fun _ ↦ rfl }
    refine (TauCeti.SerreGraph.isTree_iff Γ').mpr
      ⟨fromOrig.connected_of_surjective ULift.up_surjective
        (TauCeti.SerreGraph.IsTree.connected _ T.isTree),
        (TauCeti.SerreGraph.isAcyclic_iff Γ').mpr fun _ p hp ↦ ?_⟩
    have hp' := (TauCeti.SerreGraph.Hom.isReduced_mapPath_iff Γ' toOrig
      (fun _ _ _ h ↦ ULift.down_injective h) p).mpr hp
    have hnil := T.isTree.eq_nil_of_isReduced _ _ hp'
    cases p with
    | nil => rfl
    | cons _ _ => cases hnil
  action :=
    { toFun := fun g ↦
        { equivV := Equiv.ulift.trans ((T.action g).equivV.trans Equiv.ulift.symm)
          equivE := Equiv.ulift.trans ((T.action g).equivE.trans Equiv.ulift.symm)
          map_src := fun e ↦ congrArg ULift.up ((T.action g).map_src e.down)
          map_rev := fun e ↦ congrArg ULift.up ((T.action g).map_rev e.down) }
      map_one' := TauCeti.SerreGraph.Iso.ext (fun ⟨v⟩ ↦ congrArg ULift.up (one_smul G v))
        (fun ⟨e⟩ ↦ congrArg ULift.up (one_smul G e))
      map_mul' := fun g₁ g₂ ↦ TauCeti.SerreGraph.Iso.ext
        (fun ⟨v⟩ ↦ congrArg ULift.up (mul_smul g₁ g₂ v))
        (fun ⟨e⟩ ↦ congrArg ULift.up (mul_smul g₁ g₂ e)) }
  action_smul_ne_rev g e h := T.smul_ne_rev g e.down (ULift.up.inj h)

/-- The infinite cyclic group `Multiplicative ℤ` fails Serre's Property (FA) in all universes
`u, v`, witnessed by translation on the simplicial line `TauCeti.GTree.line`. -/
theorem Group.not_hasPropertyFA_multiplicative_int :
    ¬ Group.HasPropertyFA.{u, v} (Multiplicative ℤ) := by
  intro hFA
  obtain ⟨⟨v⟩, hv⟩ := hFA (uliftGTree.{u, v} TauCeti.GTree.line)
  exact TauCeti.GTree.isHyperbolic_iff.mp
    (TauCeti.GTree.line_isHyperbolic (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1))
    v (ULift.up.inj (hv (Multiplicative.ofAdd (1 : ℤ))))

/-- Any group `G` with Property (FW) admits only the trivial homomorphism into `Multiplicative ℤ`.
-/
theorem Group.HasPropertyFW.monoidHom_multiplicative_int_eq_one {G : Type u} [Group G]
    (hG : Group.HasPropertyFW G) (φ : G →* Multiplicative ℤ) : φ = 1 := by
  have hfin := hG.finite_range_of_hasPropertyPW Group.hasPropertyPW_multiplicative_int φ
  ext g
  by_contra hg1
  have hk0 : (φ g).toAdd ≠ 0 := fun h ↦ hg1 (Multiplicative.toAdd.injective h)
  have hinj : Function.Injective (fun n : ℕ ↦ φ (g ^ n)) := fun a b hab ↦ by
    have hpow : ∀ m : ℕ, (φ (g ^ m)).toAdd = (m : ℤ) * (φ g).toAdd := fun m ↦ by
      rw [map_pow, toAdd_pow, nsmul_eq_mul]
    exact Nat.cast_injective (mul_right_cancel₀ hk0
      ((hpow a).symm.trans ((congrArg Multiplicative.toAdd hab).trans (hpow b))))
  exact hfin.not_infinite ((Set.infinite_range_of_injective hinj).mono
    (Set.range_subset_iff.mpr fun n ↦ ⟨g ^ n, rfl⟩))

/-- Additive-codomain form: any group `G` with Property (FW) admits only the zero additive
homomorphism `Additive G →+ ℤ`. -/
theorem Group.HasPropertyFW.addMonoidHom_int_eq_zero {G : Type u} [Group G]
    (hG : Group.HasPropertyFW G) (ψ : Additive G →+ ℤ) : ψ = 0 := by
  let φ : G →* Multiplicative ℤ :=
    { toFun := fun g ↦ Multiplicative.ofAdd (ψ (Additive.ofMul g))
      map_one' := by simp
      map_mul' := fun _ _ ↦ by rw [ofMul_mul, map_add, ofAdd_add] }
  have hφ := hG.monoidHom_multiplicative_int_eq_one φ
  refine AddMonoidHom.ext fun x ↦ ?_
  simpa [φ] using congrArg (fun f : G →* Multiplicative ℤ ↦ (f (Additive.toMul x)).toAdd) hφ

end ObstructionsAndInt

/-! ### Finite-index subgroup invariance of Property (FW) -/

section FiniteIndex

/-- Finite-index ascent of Property (FW): if `H ≤ G` has finite index (`H.index ≠ 0`) and `H` has
Property (FW), then `G` has Property (FW). -/
theorem Group.HasPropertyFW.of_finiteIndex_subgroup {G : Type u} [Group G] {H : Subgroup G}
    (hidx : H.index ≠ 0) (hH : Group.HasPropertyFW H) : Group.HasPropertyFW G := by
  have _ : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hidx
  have _ : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  exact Group.hasPropertyFW_iff.mpr fun S _ A hA ↦
    MulAction.IsTransfixed.of_finite_quotient hA (hH.isTransfixed (hA.subgroup H))

/-- Finite-index descent of Property (FW): if `G` has Property (FW) and `H ≤ G` has finite index
(`H.index ≠ 0`), then `H` has Property (FW). -/
theorem Group.HasPropertyFW.subgroup_of_index_ne_zero {G : Type u} [Group G] {H : Subgroup G}
    (hG : Group.HasPropertyFW G) (hidx : H.index ≠ 0) : Group.HasPropertyFW H := by
  have _ : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hidx
  have _ : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  refine Group.hasPropertyFW_iff.mpr fun S _ A hA ↦ ?_
  let _ : MulAction G ((G ⧸ H) × S) := MulAction.coinducedCosetAction H S
  exact MulAction.IsTransfixed.of_coinducedCoset (hG.isTransfixed hA.coinducedCoset)

/-- Finite-index invariance of Property (FW): for any subgroup `H ≤ G` with finite index
(`H.index ≠ 0`), `G` has Property (FW) if and only if `H` has Property (FW). -/
theorem Group.hasPropertyFW_iff_of_index_ne_zero {G : Type u} [Group G] {H : Subgroup G}
    (hidx : H.index ≠ 0) : Group.HasPropertyFW G ↔ Group.HasPropertyFW H :=
  ⟨fun hG ↦ hG.subgroup_of_index_ne_zero hidx, fun hH ↦ .of_finiteIndex_subgroup hidx hH⟩

/-- Typeclass form of `Group.hasPropertyFW_iff_of_index_ne_zero` under `[H.FiniteIndex]`. -/
theorem Group.hasPropertyFW_iff_of_finiteIndex {G : Type u} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : Group.HasPropertyFW G ↔ Group.HasPropertyFW H :=
  Group.hasPropertyFW_iff_of_index_ne_zero Subgroup.index_ne_zero

end FiniteIndex

end
